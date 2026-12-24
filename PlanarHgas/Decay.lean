import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Bounds on the radius from a derivative estimate on the corrected log radius. -/

namespace PlanarHgas
open Set

-- Preserve the pointwise derivative bound P at the mean-value point.
private theorem log_radius_mvt {r g : ℝ → ℝ} {T : ℝ} {P : ℝ → ℝ → Prop}
    (ht : 0 < T) (hr : ContinuousOn r (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < r t)
    (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ v : ℝ, HasDerivAt (fun s => Real.log (r s) - g s) v t ∧ P t v) :
    ∃ t ∈ Ioo 0 T, ∃ v : ℝ, P t v ∧
      Real.log (r T) = Real.log (r 0) + (g T - g 0) + v * T := by
  let F (t : ℝ) := Real.log (r t) - g t
  have hF : ContinuousOn F (Icc 0 T) := (hr.log fun t h => (hp t h).ne').sub hg
  choose! v dv hv using hd
  obtain ⟨t, h, heq⟩ := exists_hasDerivAt_eq_slope F v ht hF dv
  rw [sub_zero, eq_div_iff ht.ne'] at heq
  refine ⟨t, h, v t, hv t h, ?_⟩
  unfold F at heq
  linarith only [heq]

/-- The potential bounds the possible increase in radius during decay. -/
theorem decay_bound {r g : ℝ → ℝ} {T M c : ℝ} {k : ℕ}
    (ht : 0 < T) (hr : ContinuousOn r (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < r t)
    (hg : ContinuousOn g (Icc 0 T)) (hm : |g T - g 0| ≤ M) (hc : c < 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ v : ℝ,
      HasDerivAt (fun s => Real.log (r s) - g s) v t ∧ v ≤ r t ^ k * c) :
    r T ≤ Real.exp M * r 0 := by
  obtain ⟨t, h, v, hv, heq⟩ := log_radius_mvt ht hr hp hg hd
  have hv0 : v ≤ 0 := hv.trans (mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg (hp t (Ioo_subset_Icc_self h)).le k) hc.le)
  have hl : Real.log (r T) ≤ M + Real.log (r 0) := by
    linarith only [heq, (abs_le.mp hm).2, mul_nonpos_of_nonpos_of_nonneg hv0 ht.le]
  simpa only [Real.exp_add, Real.exp_log (hp 0 (left_mem_Icc.mpr ht.le))] using
    (Real.log_le_iff_le_exp (hp T (right_mem_Icc.mpr ht.le))).mp hl

/-- As long as the radius stays above δ, its corrected logarithm decreases
at least as fast as the linear function of slope δ^k c. -/
theorem decay_time {r g : ℝ → ℝ} {T M c : ℝ} {k : ℕ}
    (ht : 0 < T) (hr : ContinuousOn r (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < r t)
    (hg : ContinuousOn g (Icc 0 T)) (hm : |g T - g 0| ≤ M) (hc : c < 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ v : ℝ,
      HasDerivAt (fun s => Real.log (r s) - g s) v t ∧ v ≤ r t ^ k * c)
    (δ : ℝ) (hdpos : 0 < δ) (hδ : ∀ t ∈ Icc 0 T, δ ≤ r t) :
    Real.log (r T) ≤ Real.log (r 0) + M + δ ^ k * c * T := by
  obtain ⟨t, h, v, hv, heq⟩ := log_radius_mvt ht hr hp hg hd
  have hpow := pow_le_pow_left₀ hdpos.le (hδ t (Ioo_subset_Icc_self h)) k
  have hv' : v ≤ δ ^ k * c := hv.trans (mul_le_mul_of_nonpos_right hpow hc.le)
  rw [heq]
  exact add_le_add (add_le_add le_rfl (abs_le.mp hm).2) (mul_le_mul_of_nonneg_right hv' ht.le)

/-- A nondecreasing corrected log radius prevents convergence to zero
when the change in potential is uniformly bounded. -/
theorem growth_bound {r g : ℝ → ℝ} {T M : ℝ}
    (ht : 0 < T) (hr : ContinuousOn r (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < r t)
    (hg : ContinuousOn g (Icc 0 T)) (hm : |g T - g 0| ≤ M)
    (hd : ∀ t ∈ Ioo 0 T, ∃ v : ℝ, HasDerivAt (fun s => Real.log (r s) - g s) v t ∧ 0 ≤ v) :
    Real.exp (-M) * r 0 ≤ r T := by
  obtain ⟨_, _, v, hv, heq⟩ := log_radius_mvt ht hr hp hg hd
  have hl : -M + Real.log (r 0) ≤ Real.log (r T) := by
    linarith only [heq, (abs_le.mp hm).1, mul_nonneg hv ht.le]
  simpa only [Real.exp_add, Real.exp_log (hp 0 (left_mem_Icc.mpr ht.le))] using
    (Real.le_log_iff_exp_le (hp T (right_mem_Icc.mpr ht.le))).mp hl

end PlanarHgas
