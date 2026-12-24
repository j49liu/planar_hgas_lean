import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A radial growth estimate in terms of angular distance from a fixed ray. -/

namespace PlanarHgas
open Set

/-- If angular speed is bounded by distance times the radial rate, a change
in log distance forces a corresponding increase in log radius. -/
theorem log_distance {R Ω r θ : ℝ → ℝ} {a C T : ℝ} {k : ℕ}
    (ht : 0 < T) (hr : ContinuousOn r (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 < r t) (hθ : ContinuousOn θ (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T, θ t ≠ a)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * Ω (θ t)) t ∧
      HasDerivAt (fun u => Real.log (r u)) (r t ^ k * R (θ t)) t)
    (hb : ∀ t ∈ Ioo 0 T, |Ω (θ t)| ≤ C * |θ t - a| * R (θ t)) :
    |Real.log (|θ T - a|) - Real.log (|θ 0 - a|)| ≤ C * (Real.log (r T) - Real.log (r 0)) := by
  let g (t : ℝ) := Real.log (θ t - a)
  have hne (t) (h : t ∈ Icc 0 T) : θ t - a ≠ 0 := sub_ne_zero.mpr (ha t h)
  have hg : ContinuousOn g (Icc 0 T) := (hθ.sub continuousOn_const).log hne
  -- Choose the sign of the total change before applying the mean value theorem.
  obtain ⟨σ, hσ, he⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * (g T - g 0) = |g T - g 0| := by
    rcases le_total 0 (g T - g 0) with h | h
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos h]⟩
  let F (t : ℝ) := σ * g t - C * Real.log (r t)
  let v (t : ℝ) := σ * (r t ^ k * Ω (θ t) / (θ t - a)) - C * (r t ^ k * R (θ t))
  have hF : ContinuousOn F (Icc 0 T) := (continuousOn_const.mul hg).sub
    (continuousOn_const.mul (hr.log fun t h => (hn t h).ne'))
  have dF (t) (h : t ∈ Ioo 0 T) : HasDerivAt F (v t) t := by
    obtain ⟨dθ, dr⟩ := hd t h
    have dg := (dθ.sub_const a).log (hne t (Ioo_subset_Icc_self h))
    exact (dg.const_mul σ).fun_sub (dr.const_mul C)
  obtain ⟨t, h, hs⟩ := exists_hasDerivAt_eq_slope F v ht hF dF
  have hv : v t ≤ 0 := by
    have hp := pow_pos (hn t (Ioo_subset_Icc_self h)) k
    apply sub_nonpos.mpr
    apply (le_abs_self _).trans
    rw [abs_mul, hσ, one_mul, abs_div, abs_mul, abs_of_pos hp,
      div_le_iff₀ (abs_pos.mpr (hne t (Ioo_subset_Icc_self h)))]
    exact (mul_le_mul_of_nonneg_left (hb t h) hp.le).trans_eq (by ring)
  rw [sub_zero, eq_div_iff ht.ne'] at hs
  have hdrop : F T - F 0 ≤ 0 := hs ▸ mul_nonpos_of_nonpos_of_nonneg hv ht.le
  rw [Real.log_abs, Real.log_abs]
  change |g T - g 0| ≤ _
  rw [← he]
  unfold F at hdrop
  linarith only [hdrop]

end PlanarHgas
