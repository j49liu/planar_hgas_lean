import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Integer heights for the unique solution of a consistent system of linear equations. -/

namespace PlanarHgas.FactorHeight

open Matrix Finset

variable {ι : Type} [Fintype ι] {b : ℕ}

/-- The determinant bound uses the permutation expansion and n! ≤ (2ⁿ)ⁿ. -/
theorem det_bits [DecidableEq ι] (M : Matrix ι ι ℤ)
    (hm : ∀ i j, |M i j| ≤ (2 : ℤ) ^ b) :
    |M.det| ≤ (2 : ℤ) ^ ((Fintype.card ι + b) * Fintype.card ι) := by
  let n := Fintype.card ι
  have hn : (n.factorial : ℤ) ≤ (2 ^ n : ℤ) ^ n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  rw [det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (((2 : ℤ) ^ b) ^ n) ?_).trans
  · rw [card_univ, Fintype.card_perm, nsmul_eq_mul, add_mul, pow_add, pow_mul, pow_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · intro σ _
    rw [abs_mul, abs_unit_intCast, one_mul, abs_prod]
    have h := prod_le_prod (s := univ) (fun i _ => abs_nonneg (M (σ i) i))
      (fun i _ => hm (σ i) i)
    simpa [n] using h

/-- Choose a nonsingular square subsystem. Rows may be indexed by all
natural numbers, as in coefficient comparison for polynomial identities. -/
private theorem choose_rows [DecidableEq ι] (v : ℕ → ι → ℚ)
    (hk : ∀ y : ι → ℚ, (∀ i, v i ⬝ᵥ y = 0) → y = 0) :
    ∃ a : ι → ℕ, IsUnit (Matrix.of (v ∘ a)) := by
  obtain ⟨κ, a, _, hs, hi⟩ := exists_linearIndependent' ℚ v
  haveI : Finite κ := hi.finite
  letI : Fintype κ := Fintype.ofFinite κ
  have hinj : Function.Injective (Matrix.of (v ∘ a)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    apply hk y
    intro i
    have hv : v i ∈ Submodule.span ℚ (Set.range (v ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span ⟨i, rfl⟩
    generalize v i = z at hv ⊢
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact congrFun hy k
    | zero => simp
    | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have h₁ := LinearMap.finrank_le_finrank_of_injective hinj
  have h₂ := hi.fintype_card_le_finrank
  rw [Module.finrank_pi, Module.finrank_pi] at h₁
  rw [Module.finrank_pi] at h₂
  let e := Fintype.equivOfCardEq (le_antisymm h₁ h₂)
  exact ⟨a ∘ e, linearIndependent_rows_iff_isUnit.mp (hi.comp e e.injective)⟩

/-- Cramer's rule gives a single integer denominator for every coordinate.
The same bit bound applies to that denominator and to each numerator. -/
theorem system_bits (M : ℕ → ι → ℤ) (v : ℕ → ℤ) (x : ι → ℚ)
    (hm : ∀ k i, |M k i| ≤ (2 : ℤ) ^ b) (hv : ∀ k, |v k| ≤ (2 : ℤ) ^ b)
    (hx : ∀ k, ∑ i, (M k i : ℚ) * x i = (v k : ℚ))
    (hk : ∀ y : ι → ℚ, (∀ k, ∑ i, (M k i : ℚ) * y i = 0) → y = 0) :
    let H := (Fintype.card ι + b) * Fintype.card ι
    ∃ (c : ℤ) (w : ι → ℤ), c ≠ 0 ∧ |c| ≤ (2 : ℤ) ^ H ∧
      (∀ i, |w i| ≤ (2 : ℤ) ^ H) ∧ ∀ i, (w i : ℚ) = c * x i := by
  classical
  obtain ⟨a, ha⟩ := choose_rows (fun k i => (M k i : ℚ)) hk
  let A : Matrix ι ι ℤ := Matrix.of (M ∘ a)
  let u := v ∘ a
  let f := Int.castRingHom ℚ
  have hd : A.det ≠ 0 := by
    have hunit : IsUnit (f.mapMatrix A) := ha
    have hn := ((isUnit_iff_isUnit_det _).mp hunit).ne_zero
    rw [← RingHom.map_det] at hn
    exact fun h => hn (by rw [h, map_zero])
  have hy : (f.mapMatrix A) *ᵥ x = f ∘ u := funext fun i => hx (a i)
  refine ⟨A.det, A.cramer u, hd, det_bits A (fun i j => hm (a i) j), ?_, ?_⟩
  · intro i
    rw [cramer_apply]
    apply det_bits
    intro j k
    rw [updateCol_apply]
    split
    · exact hv (a j)
    · exact hm (a j) k
  · intro i
    change f (A.cramer u i) = f A.det * x i
    rw [cramer_apply, RingHom.map_det, RingHom.map_det]
    have he : f.mapMatrix (A.updateCol i u) = (f.mapMatrix A).updateCol i (f ∘ u) :=
      map_updateCol f
    rw [he, ← cramer_apply, ← hy, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec]
    rfl

end PlanarHgas.FactorHeight
