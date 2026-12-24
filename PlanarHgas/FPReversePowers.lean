import PlanarHgas.FPReverseSolve
import PlanarHgas.DenseResidues

/-! Power sums of the residues and the pairwise scaled differences.
Unreduced polynomial powers are a polynomial-cost alternative program
for the same residue functional. -/

namespace PlanarHgas.BitModel

open DenseRat Subdivision Polynomial
open private modPow from PlanarHgas.DenseResiduePowers

private theorem power_real (p : Coefs) (k : ℕ) :
    poly (Mobius.power (p,[]) k).1 = (poly p)^k := by
  induction k with
  | zero => simp [Mobius.power,Mobius.const,poly_cons]
  | succ k ih => simp [Mobius.power,Mobius.times,poly_sub,poly_mul,ih,pow_succ]

private theorem power_mod (d p : Coefs) (k : ℕ) :
    poly d ∣ poly (modPow d p k) - (poly p)^k := by
  induction k with
  | zero => simp [modPow,poly_cons]
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih
    rw [modPow,poly_rem,poly_mul,pow_succ]
    refine ⟨w*poly p - (poly (modPow d p k)*poly p) / poly d,?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    linear_combination poly p * hw

private theorem power_entry (d p : Coefs) (k i : ℕ) :
    (rem (mul (Mobius.power (p,[]) k).1 (deriv d)) d)[i]?.getD 0 =
      (rem (mul (modPow d p k) (deriv d)) d)[i]?.getD 0 := by
  apply Rat.cast_injective (α := ℝ)
  rw [← coeff_poly,← coeff_poly,poly_rem,poly_rem,poly_mul,poly_mul,power_real]
  congr 1
  symm
  apply Polynomial.mod_eq_of_dvd_sub
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (power_mod d p k) _

variable {A : Type} [Width A] [HasFuel A] {n j : A → ℕ} {p d : A → Coefs}

theorem FP.residuePower (hd : FP d) (hp : FP p) (hn : Small n) :
    FP (fun x => DenseRat.residuePower (d x) (p x) (n x)) := by
  obtain ⟨r,hr⟩ := hn.bound
  have hpow := (hp.pair (.const ([]:Coefs))).gaussPower hn.fp r hr
  have hm := mul_fp.comp (hpow.fst.pair (deriv_fp.comp hd))
  have hv := rem_fp.comp (hm.pair hd)
  have hk := (deg_fp.comp hd).nsub (.const 1)
  apply (((hv.getElem? hk).getD (.const 0)).qdiv (lc_fp.comp hd)).congr
  intro x
  exact congrArg (· / lc (d x)) (power_entry (d x) (p x) (n x) _)

theorem Small.factorial (hn : Small n) : FP (fun x => (n x).factorial) := by
  apply (nat_prod_fp.comp ((FP.id.nadd (.const 1)).map.comp hn.rangeList)).congr
  intro x
  generalize n x = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.factorial_succ,List.range_succ,List.map_append,List.prod_append,ih]
    simp [Nat.mul_comm]

theorem Small.choose (hn : Small n) (hj : Small j) :
    FP (fun x => (n x).choose (j x)) := by
  have h := hn.factorial.ndiv (hj.factorial.nmul (hn.sub hj).factorial)
  apply ((hj.fp.nle hn.fp).cond h (.const 0)).congr
  intro x
  by_cases he : j x ≤ n x
  · simp [he,Nat.choose_eq_factorial_div_factorial he]
  · simp [he,Nat.choose_eq_zero_of_lt (lt_of_not_ge he)]

theorem rationalSum_fp : FP (fun xs : Coefs => xs.sum) := by
  have he (xs : Coefs) : xs.foldr (· + ·) 0 = xs.sum := by
    induction xs <;> simp_all
  have h (xs : Coefs) : Sized (bits xs + 1) xs.sum := by
    induction xs with
    | nil => exact Sized.zero
    | cons x xs ih =>
      rw [List.sum_cons,bits_cons]
      exact ((sized_bits x).add ih).mono (by omega)
  apply (FP.foldr (f := fun x y : ℚ => x+y) (z := 0) (FP.id.fst.qadd FP.id.snd)
    (C 2*(X+1)+C 4) ?_).congr he
  intro xs
  simp only [he,eval_add,eval_mul,eval_X,eval_C,eval_one]
  exact bits_sized (h xs)

theorem Small.sumRange (hn : Small n) {f : A → ℕ → ℚ}
    (hf : FP (fun t : A × ℕ => f t.1 (min t.2 (n t.1)))) :
    FP (fun x => ∑ i ∈ Finset.range (n x), f x i) := by
  apply (rationalSum_fp.comp (hn.rangeList.mapWith hf)).congr
  intro x
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [min_eq_left (Finset.mem_range.mp hi).le]

/-- The index of a computed sequence may be any polynomially bounded
count on the current data, including the counters of an enclosing loop. -/
def TermFP (f : A → ℕ → ℚ) : Prop :=
  ∀ {B : Type} [Width B] [HasFuel B] {u : B → A} {k : B → ℕ},
    FP u → Small k → FP (fun x => f (u x) (k x))

omit [HasFuel A] in
theorem FP.residuePowers (hd : FP d) (hp : FP p) :
    TermFP (fun x => DenseRat.residuePower (d x) (p x)) := by
  intro B _ _ u k hu hk
  exact (hd.comp hu).residuePower (hp.comp hu) hk

omit [HasFuel A] in
theorem TermFP.differences {f : A → ℕ → ℚ} (hf : TermFP f) :
    TermFP (fun x => differencePower (f x)) := by
  intro B _ _ u k hu hk
  let summand := fun (x : B) (i : ℕ) =>
    (-1 : ℚ) ^ (i + k x) * f (u x) i * f (u x) (k x - i) * (k x).choose i
  have hs : FP (fun x => ∑ i ∈ Finset.range (k x+1), summand x i) := by
    apply (hk.add (.const 1)).sumRange
    have hn := hk.compFP (FP.id (A := B × ℕ)).fst
    have hi := Small.cap FP.id.snd (hn.add (.const 1))
    have hv := hu.comp (FP.id (A := B × ℕ)).fst
    exact ((((FP.const (-1)).qpow (hi.add hn)).qmul (hf hv hi)).qmul
      (hf hv (hn.sub hi))).qmul (hn.choose hi).toRat
  have h2 : Small (fun x => k x / 2) := by
    obtain ⟨p,hp⟩ := hk.bound
    exact ⟨hk.fp.ndiv (.const 2),p,fun x => (Nat.div_le_self ..).trans (hp x)⟩
  have hd := hs.qdiv ((FP.const (-4)).qpow h2)
  apply (((hk.fp.nmod (.const 2)).neq (.const 0)).cond hd (.const 0)).congr
  simp [differencePower,summand,Nat.even_iff]

end PlanarHgas.BitModel
