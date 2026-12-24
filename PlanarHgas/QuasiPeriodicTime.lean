import PlanarHgas.QuasiBase

/-! The return time and radial increment at zero turn integral.
The angular period L is the period of the weighted circle. -/

namespace PlanarHgas.Quasi
open Set Real

variable {L : ℝ} {R Ω : ℝ → ℝ}

/-- A lower bound on the radius gives a common time horizon for a complete
turn, including when the angle decreases. -/
theorem full_turn_time (hL : 0 < L) (k : ℕ) (hΩ : Continuous Ω)
    (pΩ : Function.Periodic Ω L) (hne : ∀ θ, Ω θ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ θ r : ℝ → ℝ, (∀ t ∈ Ioo 0 T, ε ≤ r t) →
      ContinuousOn θ (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * Ω (θ t)) t) →
      ∃ t ∈ Ioo 0 T, θ t = θ 0 + L ∨ θ t = θ 0 - L := by
  obtain ⟨_, ⟨x, rfl⟩, hmin⟩ := (pΩ.compact_of_continuous hL.ne' hΩ).exists_isMinOn
    (range_nonempty Ω) continuous_abs.continuousOn
  have hm := abs_pos.mpr (hne x)
  have hspeed := mul_pos (pow_pos hε k) hm
  obtain ⟨T, hT⟩ := exists_gt (L / (ε ^ k * |Ω x|))
  have ht := (div_pos hL hspeed).trans hT
  refine ⟨T, ht, ?_⟩
  intro θ r hr hθ hd
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope θ _ ht hθ hd
  rw [sub_zero, eq_div_iff ht.ne'] at heq
  have htravel : L < r s ^ k * |Ω (θ s)| * T := by
    rw [div_lt_iff₀ hspeed, mul_comm T] at hT
    exact hT.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hε.le (hr s hs) k) (hmin (mem_range_self (θ s))) hm.le
        (pow_nonneg (hε.le.trans (hr s hs)) k)) ht.le)
  rcases lt_or_gt_of_ne (hne (θ s)) with hneg | hpos
  · rw [abs_of_neg hneg, mul_neg, neg_mul, heq] at htravel
    have hmem : θ 0 - L ∈ Ioo (θ T) (θ 0) :=
      ⟨by linarith only [htravel], sub_lt_self _ hL⟩
    obtain ⟨t, hh, he⟩ := intermediate_value_Ioo' ht.le hθ hmem
    exact ⟨t, hh, Or.inr he⟩
  · rw [abs_of_pos hpos, heq] at htravel
    have hmem : θ 0 + L ∈ Ioo (θ 0) (θ T) :=
      ⟨lt_add_of_pos_right _ hL, by linarith only [htravel]⟩
    obtain ⟨t, hh, he⟩ := intermediate_value_Ioo ht.le hθ hmem
    exact ⟨t, hh, Or.inl he⟩

/-- For vanishing turn integral the primitive of R/Ω is periodic.
Its oscillation bounds the change of log radius on every segment. -/
theorem zero_turn_potential (hL : 0 < L) (hR : Continuous R) (hΩ : Continuous Ω)
    (pR : Function.Periodic R L) (pΩ : Function.Periodic Ω L)
    (hne : ∀ t, Ω t ≠ 0) (hi : (∫ t in (0 : ℝ)..L, R t / |Ω t|) = 0) :
    ∃ (F : ℝ → ℝ) (M : ℝ), Function.Periodic F L ∧ (∀ a b, |F a - F b| ≤ M) ∧
      ∀ t, HasDerivAt F (R t / Ω t) t := by
  let f (t : ℝ) := R t / Ω t
  have hf : Continuous f := hR.div hΩ hne
  have pf : Function.Periodic f L := by
    intro t
    unfold f
    rw [pR t, pΩ t]
  obtain ⟨σ, hσ⟩ := angular_orientation hΩ hne
  have hz : (∫ t in (0 : ℝ)..L, f t) = 0 := by
    have he : f = fun t => σ * (R t / |Ω t|) := by
      funext t
      unfold f
      rw [div_eq_mul_inv, hσ t, div_eq_mul_inv, mul_left_comm]
    rw [he, intervalIntegral.integral_const_mul, hi, mul_zero]
  let F (t : ℝ) := ∫ s in (0 : ℝ)..t, f s
  have dF (t) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (dF t).continuousAt
  have pF : Function.Periodic F L := by
    intro t
    unfold F
    rw [pf.intervalIntegral_add_eq_add 0 t (fun a b => hf.intervalIntegrable a b),
      zero_add, hz, add_zero]
  obtain ⟨M,hM⟩ := (pF.isBounded_of_continuous hL.ne' hF).exists_norm_le
  have hb (t : ℝ) : |F t| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (F t) (mem_range_self _)
  exact ⟨F,M+M,pF,potential_difference hb,dF⟩

theorem gauge_increment {F r θ : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hne : ∀ t, Ω t ≠ 0) (dF : ∀ t, HasDerivAt F (R t / Ω t) t)
    (ht : 0 < T) (hr : ContinuousOn r (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < r t)
    (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * Ω (θ t)) t ∧
      HasDerivAt (fun s => log (r s)) (r t ^ k * R (θ t)) t) :
    r T = exp (F (θ T) - F (θ 0)) * r 0 := by
  let H (t : ℝ) := log (r t) - F (θ t)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun u => (dF u).continuousAt
  have hH : ContinuousOn H (Icc 0 T) :=
    (hr.log fun t h => (hp t h).ne').sub (hF.comp_continuousOn hθ)
  have dH (t) (h : t ∈ Ioo 0 T) : HasDerivAt H 0 t := by
    obtain ⟨dθ, dr⟩ := hd t h
    convert! dr.fun_sub ((dF (θ t)).comp t dθ) using 1
    rw [mul_left_comm, div_mul_cancel₀ _ (hne (θ t)), sub_self]
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope H (fun _ => 0) ht hH dH
  rw [sub_zero, eq_div_iff ht.ne', zero_mul] at he
  unfold H at he
  have hh : log (r T) = F (θ T) - F (θ 0) + log (r 0) := by linarith only [he]
  simpa only [exp_add, exp_log (hp T (right_mem_Icc.mpr ht.le)),
    exp_log (hp 0 (left_mem_Icc.mpr ht.le))] using congrArg exp hh

end PlanarHgas.Quasi
