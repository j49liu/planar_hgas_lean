import PlanarHgas.EmitQuery
import PlanarHgas.DenseInt

/-! Generate the integer program from two lists in ascending coefficient
order. Degree and coefficient bit bounds are computed from the lists. -/

namespace PlanarHgas.Slp.Emit
open Polynomial DenseRat

def bits : List ℤ → ℕ
  | [] => 0
  | z :: xs => max (z.natAbs.log2 + 1) (bits xs)

theorem bits_bound (xs : List ℤ) (i : ℕ) : |(intPoly xs).coeff i| ≤ (2 : ℤ)^bits xs := by
  rw [coeff_intPoly]
  induction xs generalizing i with
  | nil => simp
  | cons z xs ih =>
    rw [bits]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, ← Int.natCast_natAbs]
      exact_mod_cast (Nat.lt_log2_self (n := z.natAbs)).le.trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ (bits xs)))
    | succ i =>
      simp only [List.getElem?_cons_succ]
      exact (ih i).trans (pow_le_pow_right₀ (by decide) (le_max_right _ _))

def degree (d : List ℤ) := DenseRat.deg (d.map (fun x : ℤ => (x : ℚ)))

theorem degree_eq (d : List ℤ) : degree d = (intPoly d).natDegree := by
  rw [degree, deg_eq, ← map_intPoly, natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective ℤ ℝ)]

noncomputable def input (d a : List ℤ) : IntegralInput := ⟨intPoly a, intPoly d⟩

/-- A valid input of denominator degree below two must have zero
numerator. Its strict sign test returns false in both orientations. -/
def denseQuery (d a : List ℤ) (σ : ℤ) : Σ m, Program m :=
  let n := degree d
  if 2 ≤ n then
    query n (bits d) (bits a) (fun i => d[i]?.getD 0) (fun i => a[i]?.getD 0) σ
  else ⟨1, Program.one.step .sub 0 0⟩

theorem denseQuery_spec {d a : List ℤ} {σ : ℤ} (hv : (input d a).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) (hσ : σ = 1 ∨ σ = -1) :
    let p := denseQuery d a σ
    p.1 ≤ queryCost (degree d) (bits d) (bits a) ∧
      (0 < (σ : ℝ) * (input d a).value ↔ p.2.positive) := by
  dsimp only [denseQuery]
  rw [degree_eq]
  split
  · rename_i hn
    rw [if_pos hn]
    rw [show (fun i => d[i]?.getD 0) = (intPoly d).coeff from
          funext fun i => (coeff_intPoly d i).symm,
        show (fun i => a[i]?.getD 0) = (intPoly a).coeff from
          funext fun i => (coeff_intPoly a i).symm]
    have h := query_spec (a := input d a) (τ := bits d) (τ₁ := bits a) (σ := σ) hv hn hs (bits_bound d) (bits_bound a) hσ
    dsimp only [input] at h ⊢
    exact h
  · rename_i hn
    rw [if_neg hn]
    have hz : (input d a).A = 0 := hv.1.resolve_right (by
      change ¬ (intPoly a).natDegree + 2 ≤ (intPoly d).natDegree
      omega)
    have he : (input d a).value = 0 := by
      simp [IntegralInput.value, IntegralInput.num, hz]
    refine ⟨by dsimp [queryCost]; omega, ?_⟩
    rw [he, mul_zero]
    have hp : ¬ (Program.one.step .sub 0 0).positive := by unfold Program.positive; decide
    exact iff_of_false (lt_irrefl _) hp

/-- Count one sign bit and at least one magnitude bit for every slot,
including zero and any trailing padding. -/
def listBits : List ℤ → ℕ
  | [] => 0
  | z :: xs => z.natAbs.log2 + 2 + listBits xs

theorem listBits_bounds (xs : List ℤ) :
    xs.length ≤ listBits xs ∧ bits xs ≤ listBits xs := by
  induction xs with
  | nil => simp [listBits, bits]
  | cons z xs ih =>
    rw [listBits, bits, List.length_cons]
    omega

theorem degree_le_length (d : List ℤ) : degree d ≤ d.length := by
  rw [degree_eq]
  by_contra! h
  have hn : intPoly d ≠ 0 := ne_zero_of_natDegree_gt (Nat.zero_lt_of_lt h)
  have hz := coeff_intPoly d (intPoly d).natDegree
  rw [coeff_natDegree, List.getElem?_eq_none h.le] at hz
  exact leadingCoeff_ne_zero.mpr hn hz

def gateBound (L : ℕ) := queryCost L L L

/-- Both orientations have a polynomial bound in the signed input bits. -/
theorem denseQuery_bound {d a : List ℤ} {σ : ℤ} (hv : (input d a).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) (hσ : σ = 1 ∨ σ = -1) :
    (denseQuery d a σ).1 ≤ gateBound (listBits d + listBits a) := by
  apply (denseQuery_spec hv hs hσ).1.trans
  exact queryCost_mono (((degree_le_length d).trans (listBits_bounds d).1).trans
    (Nat.le_add_right _ _)) ((listBits_bounds d).2.trans (Nat.le_add_right _ _))
    ((listBits_bounds a).2.trans (Nat.le_add_left _ _))

end PlanarHgas.Slp.Emit
