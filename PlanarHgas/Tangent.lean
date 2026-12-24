import PlanarHgas.Arctan
import PlanarHgas.Estimates

/-! The tangent substitution and the orientation factor in Lemma 4.1. -/

namespace PlanarHgas
open MeasureTheory Real

noncomputable def chartA (P Q : ℝ → ℝ → ℝ) (t : ℝ) := P 1 t + t * Q 1 t

noncomputable def chartB (P Q : ℝ → ℝ → ℝ) (t : ℝ) := Q 1 t - t * P 1 t

noncomputable def chartD (P Q : ℝ → ℝ → ℝ) (t : ℝ) := (1 + t ^ 2) * chartB P Q t

variable {P Q : ℝ → ℝ → ℝ} {d : ℕ}

/-- The vertical direction is missing from the finite tangent chart. -/
theorem vertical_ne_zero (hne : ∀ θ, angular P Q θ ≠ 0) : P 0 1 ≠ 0 := by
  simpa [angular] using hne (π / 2)

-- Both rates have the same positive scale factor on the open half-turn.
theorem chart_rates
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ d * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ d * Q x y)
    (t : ℝ) :
    radial P Q (arctan t) = cos (arctan t) ^ (d + 1) * chartA P Q t ∧
    angular P Q (arctan t) = cos (arctan t) ^ (d + 1) * chartB P Q t := by
  let x := cos (arctan t)
  have hy : sin (arctan t) = x * t := by
    unfold x
    rw [sin_arctan, cos_arctan, one_div, div_eq_inv_mul]
  have hp : P x (x * t) = x ^ d * P 1 t := by simpa only [mul_one] using hP x 1 t
  have hq : Q x (x * t) = x ^ d * Q 1 t := by simpa only [mul_one] using hQ x 1 t
  unfold radial angular chartA chartB
  rw [hy, hp, hq, pow_succ]
  unfold x
  constructor <;> ring

theorem chartB_ne_zero
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ d * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ d * Q x y)
    (hne : ∀ θ, angular P Q θ ≠ 0) (t : ℝ) : chartB P Q t ≠ 0 := by
  intro hz
  apply hne (arctan t)
  rw [(chart_rates hP hQ t).2, hz, mul_zero]

theorem chartD_ne_zero
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ d * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ d * Q x y)
    (hne : ∀ θ, angular P Q θ ≠ 0) (t : ℝ) : chartD P Q t ≠ 0 :=
  mul_ne_zero (by positivity) (chartB_ne_zero hP hQ hne t)

-- The angular rate has the same sign as its value at angle zero.
private theorem oriented_integrand {R Ω : ℝ → ℝ} (hc : Continuous Ω)
    (hne : ∀ θ, Ω θ ≠ 0) :
    (fun θ => R θ / |Ω θ|) =
      fun θ => (if 0 < Ω 0 then 1 else -1) * (R θ / Ω θ) := by
  funext θ
  split_ifs with h
  · have hθ : 0 < Ω θ := by
      by_contra! h'
      obtain ⟨u, hu⟩ := intermediate_value_univ θ 0 hc ⟨h', h.le⟩
      exact hne u hu
    rw [abs_of_pos hθ, one_mul]
  · have hθ : Ω θ < 0 := by
      by_contra! h'
      obtain ⟨u, hu⟩ := intermediate_value_univ 0 θ hc ⟨le_of_not_gt h, h'⟩
      exact hne u hu
    rw [abs_of_neg hθ, div_neg, neg_one_mul]

/-- A full forward turn gives twice the oriented integral over the tangent chart. -/
theorem tangent_substitution (hd : Odd d)
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ d * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ d * Q x y)
    (hp : Continuous (fun z : ℝ × ℝ => P z.1 z.2))
    (hq : Continuous (fun z : ℝ × ℝ => Q z.1 z.2))
    (hne : ∀ θ, angular P Q θ ≠ 0) :
    Integrable (fun t : ℝ => chartA P Q t / chartD P Q t) ∧
    turnIntegral P Q = 2 * (if 0 < chartB P Q 0 then 1 else -1) *
      ∫ t : ℝ, chartA P Q t / chartD P Q t := by
  let g (θ : ℝ) := radial P Q θ / angular P Q θ
  have hΩ := continuous_angular hp hq
  have hg : Continuous g := (continuous_radial hp hq).div hΩ hne
  have pg : Function.Periodic g π := by
    have pOdd (x y : ℝ) : P (-x) (-y) = -P x y := by
      simpa only [neg_one_mul, hd.neg_one_pow] using hP (-1) x y
    have qOdd (x y : ℝ) : Q (-x) (-y) = -Q x y := by
      simpa only [neg_one_mul, hd.neg_one_pow] using hQ (-1) x y
    intro θ
    simp only [g, radial, angular, cos_add_pi, sin_add_pi, pOdd, qOdd, neg_mul_neg]
  obtain ⟨hint, hturn⟩ := integral_periodic_arctan hg pg
  have hchart : (fun t => g (arctan t) / (1 + t ^ 2)) =
      fun t => chartA P Q t / chartD P Q t := by
    funext t
    obtain ⟨hr, ha⟩ := chart_rates hP hQ t
    unfold g chartD
    rw [hr, ha, mul_div_mul_left _ _ (pow_ne_zero _ (cos_arctan_pos t).ne'),
      div_div, mul_comm (chartB P Q t)]
  rw [hchart] at hint hturn
  refine ⟨hint, ?_⟩
  have hzero : angular P Q 0 = chartB P Q 0 := by simp [angular, chartB]
  unfold turnIntegral
  rw [oriented_integrand (R := radial P Q) hΩ hne, hzero,
    intervalIntegral.integral_const_mul, hturn]
  ring

end PlanarHgas
