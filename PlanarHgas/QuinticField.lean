import PlanarHgas.QuinticExpansion
import PlanarHgas.QuinticChart
import PlanarHgas.QuinticRoot
import PlanarHgas.Preprocessing

/-! The integral and stability of the explicit field in the quintic example. -/

namespace PlanarHgas.Quintic
open MeasureTheory Polynomial

theorem kernel_eq (t : ℝ) : kernel t = N t / M t := by
  have hw : w t ≠ 0 := by
    intro he
    simpa [w] using congrArg Complex.im he
  have h₁ : circlePoint (-13/10) (-1) t = z t / w t := by
    norm_num [circlePoint,z,w]
  have h₂ : quinticRat.map (algebraMap ℚ ℂ) = X^5-X+1 := by simp [quinticRat,quinticLabel]
  unfold kernel rootKernel
  dsimp only
  rw [h₁,h₂,N_eq,M_eq,div_mul_eq_div_div]
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_X, derivative_one,
    eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_C, eval_zero]
  have hN : 5 * z t ^ 5 - z t * w t ^ 4 =
      (z t / w t * (5 * (z t / w t)^4 - 1 + 0)) * w t ^ 5 := by field_simp; ring
  have hM : z t ^ 5 - z t * w t ^ 4 + w t ^ 5 =
      ((z t / w t)^5 - z t / w t + 1) * w t ^ 5 := by field_simp
  rw [hN,hM,mul_div_mul_right _ _ (pow_ne_zero 5 hw)]
  norm_num [w]

theorem chart_positive (t : ℝ) : 0 < chartB P Q t := by
  rw [chartB, P_chart, Q_chart]
  have hd := D_pos t
  linarith [mul_nonneg (sq_nonneg t) hd.le]

theorem rotates : ∀ θ, angular P Q θ ≠ 0 := by
  have h := (ray_chart (by decide : Odd 17)
    (dense_homogeneous 17 (fun i => (a i : ℝ))) (dense_homogeneous 17 (fun i => (b i : ℝ)))).1
  exact not_exists.mp (h.not.mpr (not_or.mpr ⟨P_vertical, not_exists.mpr
    fun t => (chart_positive t).ne'⟩))

theorem chart_ratio (t : ℝ) :
    chartA P Q t / chartD P Q t = 14 * (1+t^2)⁻¹ + (9/5) * (kernel t).re := by
  rw [kernel_eq, ← ratio, chartA, chartD, chartB, P_chart, Q_chart]
  have he : D t + t * ((1+t^2)*A t) - t * ((1+t^2)*A t-t*D t) = (1+t^2)*D t := by ring
  rw [he]
  have hd := D_pos t
  field_simp
  ring

/-- The two integer coefficient lists give the turn stated in the paper. -/
theorem exact_turn {α : ℝ} (h : quinticLabel.represents α) :
    turnIntegral P Q = 24 * Real.pi * (α + 7/6) := by
  obtain ⟨hint,he⟩ := kernel_integral h
  have ht := (tangent_substitution (by decide : Odd 17)
    (dense_homogeneous 17 (fun i => (a i : ℝ))) (dense_homogeneous 17 (fun i => (b i : ℝ)))
    (dense_smooth _ _).continuous (dense_smooth _ _).continuous rotates).2
  change turnIntegral P Q = 2 * (if 0 < chartB P Q 0 then 1 else -1) *
    ∫ t : ℝ, chartA P Q t / chartD P Q t at ht
  rw [ht, if_pos (chart_positive 0)]
  simp_rw [chart_ratio]
  rw [integral_add (integrable_inv_one_add_sq.const_mul 14) (hint.const_mul (9/5)),
    integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq, he]
  ring

theorem exact_gas : GAS (field P Q) := by
  obtain ⟨α,h,hneg,_⟩ := quintic_label
  apply (dense_gas_iff (by decide : 0 < 17)
    (fun i => (a i : ℝ)) (fun i => (b i : ℝ))).mpr
  refine Or.inr ⟨rotates, ?_⟩
  change turnIntegral P Q < 0
  rw [exact_turn h]
  exact mul_neg_of_pos_of_neg (by positivity) hneg

end PlanarHgas.Quintic
