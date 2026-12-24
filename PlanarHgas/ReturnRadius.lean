import PlanarHgas.Estimates
import PlanarHgas.Segments

/-! Return of the radius after a full turn with zero logarithmic increment. -/

namespace PlanarHgas
open Set

/-- A positive solution of the polar equations returns to its initial radius
after a full turn in either direction if the turn integral vanishes. -/
theorem radius_after_turn {P Q : Component} {k : ℕ}
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))
    (hne : ∀ θ, angular P Q θ ≠ 0) (hi : turnIntegral P Q = 0)
    {r θ : ℝ → ℝ} {T : ℝ} (ht : 0 < T) (hr : ContinuousOn r (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 < r t) (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * angular P Q (θ t)) t ∧
      HasDerivAt (fun u => Real.log (r u)) (r t ^ k * radial P Q (θ t)) t)
    (hturn : θ T = θ 0 + 2 * Real.pi ∨ θ T = θ 0 - 2 * Real.pi) : r T = r 0 := by
  let f (u : ℝ) := radial P Q u / angular P Q u
  have hΩ := continuous_angular hp.continuous hq.continuous
  have hf : Continuous f := (continuous_radial hp.continuous hq.continuous).div hΩ hne
  have pf : Function.Periodic f (2 * Real.pi) := by
    intro u
    unfold f
    rw [periodic_radial P Q u, periodic_angular P Q u]
  -- The signed angular denominator changes the turn integral by a constant factor.
  obtain ⟨σ, hσ⟩ := angular_orientation hΩ hne
  have hz : (∫ u in (0 : ℝ)..2 * Real.pi, f u) = 0 := by
    have he : f = fun u => σ * (radial P Q u / |angular P Q u|) := by
      funext u
      unfold f
      rw [div_eq_mul_inv, hσ u, div_eq_mul_inv, mul_left_comm]
    rw [he, intervalIntegral.integral_const_mul]
    change σ * turnIntegral P Q = 0
    rw [hi, mul_zero]
  let F (u : ℝ) := ∫ v in (0 : ℝ)..u, f v
  have dF (u) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have pF : Function.Periodic F (2 * Real.pi) := by
    intro u
    unfold F
    rw [pf.intervalIntegral_add_eq_add 0 u (fun a b => hf.intervalIntegrable a b),
      zero_add, hz, add_zero]
  have hreturn : F (θ T) = F (θ 0) := by
    rcases hturn with h | h
    · rw [h, pF]
    · rw [h, pF.sub_eq]
  -- The chain rule makes log r − F(θ) constant along the segment.
  let L (t : ℝ) := Real.log (r t) - F (θ t)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun u => (dF u).continuousAt
  have hL : ContinuousOn L (Icc 0 T) :=
    (hr.log fun t h => (hn t h).ne').sub (hF.comp_continuousOn hθ)
  have dL (t) (h : t ∈ Ioo 0 T) : HasDerivAt L 0 t := by
    obtain ⟨dθ, dr⟩ := hd t h
    convert! dr.fun_sub ((dF (θ t)).comp t dθ) using 1
    unfold f
    rw [mul_left_comm, div_mul_cancel₀ _ (hne (θ t)), sub_self]
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope L (fun _ => 0) ht hL dL
  rw [sub_zero, eq_div_iff ht.ne', zero_mul] at he
  unfold L at he
  rw [hreturn] at he
  apply Real.log_injOn_pos (hn T (right_mem_Icc.mpr ht.le)) (hn 0 (left_mem_Icc.mpr ht.le))
  linarith only [he]

end PlanarHgas
