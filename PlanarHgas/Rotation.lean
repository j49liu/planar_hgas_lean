import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Real.Lemmas

/-! A bounded angular potential for the rotating case of the polar criterion. -/

namespace PlanarHgas

-- The orientation of the angular flow is constant because Ω never vanishes.
theorem angular_orientation {Ω : ℝ → ℝ} (hΩ : Continuous Ω)
    (hne : ∀ θ, Ω θ ≠ 0) : ∃ σ : ℝ, ∀ θ, (Ω θ)⁻¹ = σ * |Ω θ|⁻¹ := by
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · refine ⟨-1, fun θ => ?_⟩
    have hθ : Ω θ < 0 := by
      by_contra! h
      obtain ⟨x, hx⟩ := intermediate_value_univ 0 θ hΩ ⟨h0.le, h⟩
      exact hne x hx
    rw [abs_of_neg hθ, inv_neg, neg_one_mul, neg_neg]
  · refine ⟨1, fun θ => ?_⟩
    have hθ : 0 < Ω θ := by
      by_contra! h
      obtain ⟨x, hx⟩ := intermediate_value_univ θ 0 hΩ ⟨h, h0.le⟩
      exact hne x hx
    rw [abs_of_pos hθ, one_mul]

-- Zero integral over one period makes the primitive periodic and hence bounded.
private theorem bounded_primitive {f : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hf : Continuous f) (pf : Function.Periodic f L)
    (hz : (∫ t in (0 : ℝ)..L, f t) = 0) :
    ∃ (F : ℝ → ℝ) (M : ℝ), (∀ θ, HasDerivAt F (f θ) θ) ∧ (∀ θ, |F θ| ≤ M) := by
  let F (θ : ℝ) := ∫ t in (0 : ℝ)..θ, f t
  have dF (θ) : HasDerivAt F (f θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have pF : Function.Periodic F L := by
    intro θ
    unfold F
    rw [pf.intervalIntegral_add_eq_add 0 θ (fun a b => hf.intervalIntegrable a b),
      zero_add, hz, add_zero]
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun θ => (dF θ).continuousAt
  obtain ⟨M, hM⟩ := (pF.isBounded_of_continuous hL hF).exists_norm_le
  refine ⟨F, M, dF, fun θ => ?_⟩
  simpa only [Real.norm_eq_abs] using hM (F θ) ⟨θ, rfl⟩

/-- In angular time, the logarithmic radial rate differs from a constant by
the derivative of a bounded potential. The constant is the radial increment
in log coordinates over one revolution divided by the revolution time. -/
theorem rotation_potential_period {L : ℝ} (hL : 0 < L) {R Ω : ℝ → ℝ} (hR : Continuous R) (hΩ : Continuous Ω)
    (pR : Function.Periodic R L) (pΩ : Function.Periodic Ω L)
    (hne : ∀ θ, Ω θ ≠ 0) :
    ∃ (F f : ℝ → ℝ) (M c : ℝ), (∀ θ, HasDerivAt F (f θ) θ) ∧
      (∀ θ, |F θ| ≤ M) ∧ (∀ θ, R θ - Ω θ * f θ = c) ∧
      (c < 0 ↔ (∫ θ in (0 : ℝ)..L, R θ / |Ω θ|) < 0) := by
  let g (θ : ℝ) := R θ / |Ω θ|
  let w (θ : ℝ) := 1 / |Ω θ|
  have hg : Continuous g := hR.div hΩ.abs fun θ => abs_ne_zero.mpr (hne θ)
  have hw : Continuous w := continuous_const.div hΩ.abs fun θ => abs_ne_zero.mpr (hne θ)
  let I := ∫ θ in (0 : ℝ)..L, g θ
  let T := ∫ θ in (0 : ℝ)..L, w θ
  have hT : 0 < T := intervalIntegral.intervalIntegral_pos_of_pos
    (hw.intervalIntegrable _ _) (fun θ => one_div_pos.mpr (abs_pos.mpr (hne θ))) hL
  let c := I / T
  let f (θ : ℝ) := (R θ - c) / Ω θ
  have hf : Continuous f := (hR.sub continuous_const).div hΩ hne
  have pf : Function.Periodic f L := by
    intro θ
    unfold f
    rw [pR θ, pΩ θ]
  obtain ⟨σ, hσ⟩ := angular_orientation hΩ hne
  have hz : (∫ θ in (0 : ℝ)..L, f θ) = 0 := by
    have hform : f = fun θ => σ * (g θ - c * w θ) := by
      funext θ
      unfold f g w
      rw [div_eq_mul_inv, hσ θ, div_eq_mul_inv, one_div]
      ring
    have hcw : Continuous (fun θ => c * w θ) := continuous_const.mul hw
    rw [hform, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (hg.intervalIntegrable _ _) (hcw.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    change σ * (I - I / T * T) = 0
    rw [div_mul_cancel₀ _ hT.ne', sub_self, mul_zero]
  obtain ⟨F, M, dF, hM⟩ := bounded_primitive hL.ne' hf pf hz
  refine ⟨F, f, M, c, dF, hM, ?_, ?_⟩
  · intro θ
    unfold f
    rw [mul_div_cancel₀ _ (hne θ), sub_sub_cancel]
  · change I / T < 0 ↔ I < 0
    rw [div_lt_iff₀ hT, zero_mul]

theorem rotation_potential {R Ω : ℝ → ℝ} (hR : Continuous R) (hΩ : Continuous Ω)
    (pR : Function.Periodic R (2 * Real.pi)) (pΩ : Function.Periodic Ω (2 * Real.pi))
    (hne : ∀ θ, Ω θ ≠ 0) :
    ∃ (F f : ℝ → ℝ) (M c : ℝ), (∀ θ, HasDerivAt F (f θ) θ) ∧
      (∀ θ, |F θ| ≤ M) ∧ (∀ θ, R θ - Ω θ * f θ = c) ∧
      (c < 0 ↔ (∫ θ in (0 : ℝ)..2 * Real.pi, R θ / |Ω θ|) < 0) := by
  exact rotation_potential_period Real.two_pi_pos hR hΩ pR pΩ hne

end PlanarHgas
