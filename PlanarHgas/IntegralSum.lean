import PlanarHgas.Intsign
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.RingTheory.Localization.Integral

/-! Rational linear combinations of proper rational integrals in Theorem 7.6. -/

namespace PlanarHgas

open Polynomial MeasureTheory

/-- The number πx is the integral of a rational function over the real line,
with rational coefficients, a positive denominator and a degree gap of two. -/
def Realized (x : ℝ) : Prop :=
  ∃ A D : ℚ[X], A.natDegree + 2 ≤ D.natDegree ∧
    (∀ t : ℝ, 0 < (D.map (algebraMap ℚ ℝ)).eval t) ∧
    (∫ t : ℝ, (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t) =
      Real.pi * x

def RealizedWithin (x : ℝ) (n : ℕ) : Prop :=
  ∃ A D : ℚ[X], D.natDegree ≤ n ∧ A.natDegree + 2 ≤ D.natDegree ∧
    (∀ t : ℝ, 0 < (D.map (algebraMap ℚ ℝ)).eval t) ∧
    (∫ t : ℝ, (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t) =
      Real.pi * x

theorem RealizedWithin.forget {x : ℝ} {n : ℕ} (h : RealizedWithin x n) : Realized x := by
  obtain ⟨A,D,_,he⟩ := h
  exact ⟨A,D,he⟩

theorem Realized.bounded {x : ℝ} (h : Realized x) : ∃ n, RealizedWithin x n := by
  obtain ⟨A,D,he⟩ := h
  exact ⟨_,A,D,le_rfl,he⟩

theorem realized_rat_within (b : ℚ) : RealizedWithin b 2 := by
  refine ⟨C b, 1 + X ^ 2, ?_, ?_, fun t => ?_, ?_⟩
  · rw [natDegree_add_eq_right_of_natDegree_lt (by simp)]; simp
  · rw [natDegree_add_eq_right_of_natDegree_lt (by simp)]
    simp
  · simp
    positivity
  · simp only [Polynomial.map_C, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow,
      Polynomial.map_X, eval_C, eval_add, eval_one, eval_pow, eval_X, div_eq_mul_inv]
    rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
    simp

theorem realized_rat (b : ℚ) : Realized b := (realized_rat_within b).forget

theorem RealizedWithin.rat_mul {x : ℝ} {n : ℕ} (hx : RealizedWithin x n) (c : ℚ) : RealizedWithin ((c : ℝ) * x) n := by
  obtain ⟨A, D, hn, hdeg, hD, he⟩ := hx
  refine ⟨C c * A, D, hn, (Nat.add_le_add_right (natDegree_C_mul_le c A) 2).trans hdeg, hD, ?_⟩
  simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, mul_div_assoc]
  rw [integral_const_mul, he, mul_left_comm]
  simp

theorem Realized.rat_mul {x : ℝ} (hx : Realized x) (c : ℚ) : Realized ((c : ℝ) * x) := by
  obtain ⟨_,h⟩ := hx.bounded
  exact (h.rat_mul c).forget

private theorem integrable_quotient {A D : ℚ[X]} (hdeg : A.natDegree + 2 ≤ D.natDegree)
    (hD : ∀ t : ℝ, 0 < (D.map (algebraMap ℚ ℝ)).eval t) :
    Integrable (fun t : ℝ =>
      (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t) :=
  (intsign_field (A := A.map (algebraMap ℚ ℝ)) (D := D.map (algebraMap ℚ ℝ))
    (Or.inr (by simpa only [natDegree_map] using hdeg)) (fun t => (hD t).ne')).2.1

theorem RealizedWithin.add {x y : ℝ} {m n : ℕ}
    (hx : RealizedWithin x m) (hy : RealizedWithin y n) : RealizedWithin (x + y) (m+n) := by
  obtain ⟨A, D, hm, hd, hD, ex⟩ := hx
  obtain ⟨B, E, hn, he, hE, ey⟩ := hy
  refine ⟨A * E + D * B, D * E, natDegree_mul_le.trans (Nat.add_le_add hm hn), ?_, fun t => ?_, ?_⟩
  · have hd0 : D ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    have he0 : E ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    rw [natDegree_mul hd0 he0]
    have hnum := (natDegree_add_le (A * E) (D * B)).trans
      (max_le_max natDegree_mul_le natDegree_mul_le)
    omega
  · rw [Polynomial.map_mul, eval_mul]
    exact mul_pos (hD t) (hE t)
  · rw [mul_add, ← ex, ← ey, ← integral_add (integrable_quotient hd hD)
      (integrable_quotient he hE)]
    congr 1
    funext t
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
    exact (div_add_div _ _ (hD t).ne' (hE t).ne').symm

theorem Realized.add {x y : ℝ} (hx : Realized x) (hy : Realized y) : Realized (x + y) := by
  obtain ⟨_,h⟩ := hx.bounded
  obtain ⟨_,g⟩ := hy.bounded
  exact (h.add g).forget

/-- Any finite rational linear combination has a single integral representation. -/
theorem realized_weighted_sum {ι : Type*} (s : Finset ι) (c : ι → ℚ) (x : ι → ℝ)
    (h : ∀ i ∈ s, Realized (x i)) : Realized (∑ i ∈ s, (c i : ℝ) * x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using realized_rat 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self _ _)).rat_mul (c i)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

-- The localization lemma supplies a nonzero integer multiplier. Multiplying
-- by it again gives a positive multiplier, preserving the sign of the polynomial.
theorem clear_positive (P : ℚ[X]) :
    ∃ (B : ℤ[X]) (n : ℤ), 0 < n ∧ B.natDegree = P.natDegree ∧
      B.map (algebraMap ℤ ℝ) = C (n : ℝ) * P.map (algebraMap ℚ ℝ) := by
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hpos := sq_pos_of_ne_zero (nonZeroDivisors.ne_zero hb)
  have hmap : (C b * Q).map (algebraMap ℤ ℚ) = C ((b ^ 2 : ℤ) : ℚ) * P := by
    unfold Q
    rw [Polynomial.map_mul, Polynomial.map_C, hQ]
    erw [zsmul_eq_mul]
    simp [sq, mul_assoc]
  refine ⟨C b * Q, b ^ 2, hpos, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), hmap,
      natDegree_C_mul (Int.cast_ne_zero.mpr hpos.ne')]
  · rw [IsScalarTower.algebraMap_eq ℤ ℚ ℝ, ← Polynomial.map_map, hmap,
      Polynomial.map_mul, Polynomial.map_C]
    simp

/-- Clear the two sets of coefficient denominators with a common positive
factor. The quotient and the degrees of both polynomials are unchanged. -/
theorem RealizedWithin.integer {x : ℝ} {m : ℕ} (hx : RealizedWithin x m) :
    ∃ A D : ℤ[X], D.natDegree ≤ m ∧ A.natDegree + 2 ≤ D.natDegree ∧
      (∀ t : ℝ, 0 < (D.map (algebraMap ℤ ℝ)).eval t) ∧
      (∫ t : ℝ, (A.map (algebraMap ℤ ℝ)).eval t / (D.map (algebraMap ℤ ℝ)).eval t) =
        Real.pi * x := by
  obtain ⟨A, D, hm, hdeg, hD, hint⟩ := hx
  obtain ⟨B, b, hb, db, eB⟩ := clear_positive A
  obtain ⟨E, e, he, de, eE⟩ := clear_positive D
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
  have her : 0 < (e : ℝ) := by exact_mod_cast he
  refine ⟨C e * B, C b * E, ?_, ?_, fun t => ?_, ?_⟩
  · rw [natDegree_C_mul hb.ne', de]; exact hm
  · rw [natDegree_C_mul he.ne', natDegree_C_mul hb.ne', db, de]
    exact hdeg
  · rw [Polynomial.map_mul, Polynomial.map_C, eE, eval_mul, eval_mul, eval_C, eval_C]
    exact mul_pos hbr (mul_pos her (hD t))
  · rw [← hint]
    congr 1
    funext t
    have cast (v : ℤ) : algebraMap ℤ ℝ v = (v : ℝ) := rfl
    simp only [Polynomial.map_mul, Polynomial.map_C, eB, eE, eval_mul, eval_C,
      cast, ← mul_assoc]
    rw [mul_comm (e : ℝ) (b : ℝ), mul_div_mul_left _ _ (mul_pos hbr her).ne']

theorem Realized.integer {x : ℝ} (hx : Realized x) :
    ∃ A D : ℤ[X], A.natDegree + 2 ≤ D.natDegree ∧
      (∀ t : ℝ, 0 < (D.map (algebraMap ℤ ℝ)).eval t) ∧
      (∫ t : ℝ, (A.map (algebraMap ℤ ℝ)).eval t / (D.map (algebraMap ℤ ℝ)).eval t) =
        Real.pi * x := by
  obtain ⟨_,h⟩ := hx.bounded
  obtain ⟨A,D,_,he⟩ := h.integer
  exact ⟨A,D,he⟩

end PlanarHgas
