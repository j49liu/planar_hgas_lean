import PlanarHgas.FPDense

/-! Horner evaluation, differentiation and the endpoint signs for Sturm queries. -/
namespace PlanarHgas.BitModel
open DenseRat DenseRat.Binary DenseRat.Elimination Subdivision Polynomial

theorem value_sized {x : ℚ} {a : Coefs} {n : ℕ} (hx : Sized n x)
    (ha : ∀ c ∈ a, Sized n c) : Sized (1+a.length*(n+n+1)) (Sturm.value a x) := by
  induction a with
  | nil => simpa [Sturm.value] using Sized.zero
  | cons c a ih =>
    have ht := ih (fun _ h => ha _ (List.mem_cons_of_mem _ h))
    exact ((ha _ List.mem_cons_self).add (hx.mul ht)).mono
      (by rw [List.length_cons,Nat.succ_mul]; omega)

theorem value_fp : FP (fun t : Coefs × ℚ => Sturm.value t.1 t.2) := by
  let step := fun t : (Coefs × ℚ) × ℚ × ℚ => t.2.1+t.1.2*t.2.2
  have hs : FP step := FP.id.snd.fst.qadd (FP.id.fst.snd.qmul FP.id.snd.snd)
  apply FP.reduce FP.id.fst (FP.const 0) hs (C 2*(1+X*(X+X+1))+C 4)
  rintro ⟨a,x⟩ s hv
  change bits (Sturm.value s x) ≤ _
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_one,bits_pair]
  have h : bits s ≤ bits a := bits_suffix hv
  have hh := value_sized (a := s) ((sized_bits x).mono (Nat.le_add_left _ (bits a)))
    (fun c hc => (sized_bits c).mono ((bits_mem hc).trans (by omega)))
  apply (bits_sized hh).trans
  have hl := length_le s
  gcongr
  omega

theorem signQ_fp : FP Sturm.signQ := by
  apply ((FP.id.qlt (.const 0)).cond (.const (-1))
    (((FP.const 0).qlt FP.id).cond (.const 1) (.const 0))).congr
  simp [Sturm.signQ]

theorem paritySign_fp : FP (fun n : ℕ => (-1:ℚ)^n) := by
  apply (((FP.id.nmod (.const 2)).neq (.const 0)).cond (.const 1) (.const (-1))).congr
  intro n
  simp only [decide_eq_true_eq,← Nat.even_iff]
  split
  · rename_i h
    exact h.neg_one_pow.symm
  · rename_i h
    exact (Nat.not_even_iff_odd.mp h).neg_one_pow.symm

theorem ends_fp : FP (fun t : Coefs × Coefs => Sturm.ends t.1 t.2) := by
  have st := signQ_fp.comp lc_fp
  have sb := signQ_fp.comp (lc_fp.qmul (paritySign_fp.comp deg_fp))
  exact ((st.comp FP.id.fst).imul (st.comp FP.id.snd)).isub
    ((sb.comp FP.id.fst).imul (sb.comp FP.id.snd))

open private weigh from PlanarHgas.DenseRat

private theorem weigh_len (i : ℕ) (s : Coefs) : (weigh i s).length = s.length := by
  induction s generalizing i with
  | nil => rfl
  | cons x s ih => rw [weigh,List.length_cons,ih,List.length_cons]

private theorem weigh_box {s : Coefs} {n : ℕ} (hs : bits s ≤ n) (i : ℕ)
    (hi : i+s.length ≤ n+1) : Box (n+1+1+n) (weigh i s) := by
  refine ⟨by rw [weigh_len]; have := length_le s; omega, Fits.of_mem (by omega) ?_⟩
  induction s generalizing i with
  | nil => simp [weigh]
  | cons c s ih =>
    rw [List.length_cons] at hi
    rw [bits_cons] at hs
    rw [weigh]
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · have hc : Sized n c := (sized_bits c).mono (by omega)
      have h : Sized (n+1+1) (i:ℚ) := by
        have ht := Nat.size_le.mpr (Nat.lt_two_pow_self (n := i))
        simp [Sized]
        omega
      exact h.mul hc
    · exact ih (by omega) (i+1) (by omega) z hz

/-- The suffix of the derivative starts at an index determined by
the length of the suffix already processed. -/
private theorem weigh_fp : FP (weigh 1) := by
  let step := fun t : Coefs × ℚ × Coefs =>
    (((t.1.length-t.2.2.length : ℕ):ℚ) * t.2.1) :: t.2.2
  have hs : FP step :=
    (((FP.id.fst.length.nsub FP.id.snd.snd.length).toRat).qmul FP.id.snd.fst).cons FP.id.snd.snd
  have he (a s : Coefs) (hl : s.length ≤ a.length) :
      fold step a [] s = weigh (a.length+1-s.length) s := by
    induction s with
    | nil => rfl
    | cons c s ih =>
      rw [List.length_cons] at hl
      change step (a,c,fold step a [] s) = _
      rw [ih (by omega),weigh]
      dsimp only [step]
      rw [weigh_len,List.length_cons,
        show a.length+1-(s.length+1) = a.length-s.length by omega,
        show a.length+1-s.length = a.length-s.length+1 by omega]
  apply (FP.reduce FP.id (FP.const []) hs (coefsCost (X+1+1+X)) ?_).congr
  · intro a
    rw [he a a le_rfl,show a.length+1-a.length = 1 by omega]
  · intro a s hv
    rw [he a s hv.length_le]
    apply coefs_le
    simp only [eval_add,eval_X,eval_one]
    apply weigh_box (bits_suffix hv)
    have := (length_le s).trans (bits_suffix hv)
    have := length_le a
    omega

theorem deriv_fp : FP deriv := by
  apply (FP.id.uncons.option (.const []) (weigh_fp.comp FP.id.snd.snd)).congr
  intro xs
  cases xs <;> rfl

end PlanarHgas.BitModel
