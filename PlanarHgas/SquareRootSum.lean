import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The real integral for the signed square-root sum in Proposition 7.2. -/

namespace PlanarHgas
open MeasureTheory

-- Scaling t by √a reduces each summand to the integral of 1 / (1 + t²).
private theorem squareRootTerm (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => c * a / (a + t ^ 2)) ∧
    (∫ t : ℝ, c * a / (a + t ^ 2)) = Real.pi * (c * Real.sqrt a) := by
  have hscale : (fun t : ℝ => c * a / (a + t ^ 2)) =
      fun t => c * (1 + (t / Real.sqrt a) ^ 2)⁻¹ := by
    funext t
    rw [div_pow, Real.sq_sqrt ha.le, one_add_div ha.ne', inv_div, mul_div_assoc]
  rw [hscale]
  constructor
  · exact (integrable_inv_one_add_sq.comp_div (Real.sqrt_pos.mpr ha).ne').const_mul c
  · rw [integral_const_mul, Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2)⁻¹),
      abs_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul, integral_univ_inv_one_add_sq]
    ring

variable {ι : Type*} (s : Finset ι) (b : ℝ) (c a : ι → ℝ)

/-- Absolute integrability over the real line holds for arbitrary real weights. -/
theorem integrable_squareRootSum (ha : ∀ i ∈ s, 0 < a i) :
    Integrable (fun t : ℝ => -(b / (1 + t ^ 2) + ∑ i ∈ s, c i * a i / (a i + t ^ 2))) := by
  have hb : Integrable (fun t : ℝ => b / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul b
  have hi (i) (h : i ∈ s) := (squareRootTerm (c i) (ha i h)).1
  exact (hb.add (integrable_finsetSum s hi)).neg

/-- The leading minus sign turns a negative square-root sum into a positive integral. -/
theorem integral_squareRootSum (ha : ∀ i ∈ s, 0 < a i) :
    (∫ t : ℝ, -(b / (1 + t ^ 2) + ∑ i ∈ s, c i * a i / (a i + t ^ 2))) =
      -Real.pi * (b + ∑ i ∈ s, c i * Real.sqrt (a i)) := by
  have hb : Integrable (fun t : ℝ => b / (1 + t ^ 2)) ∧
      (∫ t : ℝ, b / (1 + t ^ 2)) = Real.pi * b := by
    simpa using squareRootTerm b (a := 1) zero_lt_one
  have hi (i) (h : i ∈ s) := (squareRootTerm (c i) (ha i h)).1
  rw [integral_neg, integral_add hb.1 (integrable_finsetSum s hi), hb.2,
    integral_finsetSum s hi, neg_mul, mul_add, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i h => (squareRootTerm (c i) (ha i h)).2

end PlanarHgas
