import PlanarHgas.SquareRootSum

/-! The explicit numerator and denominator of Proposition 7.2, evaluated on ℝ. -/

namespace PlanarHgas

open MeasureTheory

variable {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ℝ) (c a : ι → ℝ)

def ssrNumerator (t : ℝ) : ℝ :=
  -(b * (∏ i ∈ s, (a i + t ^ 2)) +
    (1 + t ^ 2) * ∑ i ∈ s, c i * a i * ∏ j ∈ s.erase i, (a j + t ^ 2))

def ssrDenominator (t : ℝ) : ℝ :=
  (1 + t ^ 2) * ∏ i ∈ s, (a i + t ^ 2)

omit [DecidableEq ι] in
theorem ssrDenominator_pos (ha : ∀ i ∈ s, 0 < a i) (t : ℝ) :
    0 < ssrDenominator s a t :=
  mul_pos (by positivity)
    (Finset.prod_pos fun i hi => add_pos_of_pos_of_nonneg (ha i hi) (sq_nonneg t))

theorem ssrQuotient (ha : ∀ i ∈ s, 0 < a i) (t : ℝ) :
    ssrNumerator s b c a t / ssrDenominator s a t =
      -(b / (1 + t ^ 2) + ∑ i ∈ s, c i * a i / (a i + t ^ 2)) := by
  rw [div_eq_iff (ssrDenominator_pos s a ha t).ne', ssrNumerator, neg_mul,
      add_mul _ _ (ssrDenominator s a t), ssrDenominator,
      ← mul_assoc (b / (1 + t ^ 2)), div_mul_cancel₀ _ (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)]
  congr 2
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase s (fun j => a j + t ^ 2) hi]
  have h : a i + t ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (ha i hi) (sq_nonneg t)).ne'
  field_simp

/-- For any finite sum, including the empty sum, the quotient is
integrable and gives the strict sign test. Zero is rejected. -/
theorem ssr_integral_sign (ha : ∀ i ∈ s, 0 < a i) :
    let f := fun t : ℝ => ssrNumerator s b c a t / ssrDenominator s a t
    Integrable f ∧ ((0 < ∫ t, f t) ↔ b + ∑ i ∈ s, c i * Real.sqrt (a i) < 0) := by
  dsimp only
  simp only [ssrQuotient s b c a ha]
  refine ⟨integrable_squareRootSum s b c a ha, ?_⟩
  rw [integral_squareRootSum s b c a ha, neg_mul, neg_pos]
  conv_lhs => rhs; rw [← mul_zero Real.pi]
  exact mul_lt_mul_iff_right₀ Real.pi_pos

end PlanarHgas
