import PlanarHgas.Attraction
import PlanarHgas.Confinement

/-! The invariant-ray sufficient condition for Lyapunov stability in Section 9. -/

namespace PlanarHgas

open Set

-- A trajectory cannot visit angles at which Ω has opposite signs. Choose the
-- sign of D once for the segment so that D Ω = C |Ω| throughout its interior.
private theorem signed_coefficient {Ω a θ : ℝ → ℝ} {T C : ℝ}
    (hΩ : ContDiff ℝ 1 Ω) (ha : ContinuousOn a (Icc 0 T))
    (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * Ω (θ t)) t) (hC : 0 ≤ C) :
    ∃ D : ℝ, |D| = C ∧ ∀ t ∈ Ioo 0 T, D * Ω (θ t) = C * |Ω (θ t)| := by
  by_cases h : ∀ t ∈ Ioo 0 T, 0 ≤ Ω (θ t)
  · exact ⟨C, abs_of_nonneg hC, fun t ht => by rw [abs_of_nonneg (h t ht)]⟩
  push Not at h
  obtain ⟨s, hs, hneg⟩ := h
  refine ⟨-C, by rw [abs_neg, abs_of_nonneg hC], ?_⟩
  intro t ht
  have hnonpos : Ω (θ t) ≤ 0 := by
    by_contra! hpos
    have hc : ContinuousOn (fun u => Ω (θ u)) (Ioo 0 T) :=
      hΩ.continuous.comp_continuousOn (hθ.mono Ioo_subset_Icc_self)
    obtain ⟨u, hu, hz⟩ := isPreconnected_Ioo.intermediate_value hs ht hc
      (show (0 : ℝ) ∈ Icc (Ω (θ s)) (Ω (θ t)) from ⟨hneg.le, hpos.le⟩)
    have he : θ s = θ u :=
      angle_constant_at_zero hΩ ha hθ hd hu hz (Ioo_subset_Icc_self hs)
    exact hneg.ne (by rw [he]; exact hz)
  rw [abs_of_nonpos hnonpos, neg_mul, mul_neg]

-- Apply the mean value theorem to log r − D θ. The total angular displacement
-- is at most one turn, so the radius grows by a factor of at most exp(2πC).
private theorem ray_radius_bound {R Ω r θ : ℝ → ℝ} {T C : ℝ} {k : ℕ}
    (hΩ : ContDiff ℝ 1 Ω) (pΩ : Function.Periodic Ω (2 * Real.pi))
    (hz : ∃ θ, Ω θ = 0) (hC : 0 ≤ C) (hb : ∀ θ, R θ ≤ C * |Ω θ|)
    (ht : 0 < T) (hr : ContinuousOn r (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 < r t)
    (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * Ω (θ t)) t ∧
      HasDerivAt (fun u => Real.log (r u)) (r t ^ k * R (θ t)) t) :
    r T ≤ Real.exp (C * (2 * Real.pi)) * r 0 := by
  have dθ (t : ℝ) (h : t ∈ Ioo 0 T) := (hd t h).1
  obtain ⟨D, hD, hsign⟩ := signed_coefficient hΩ (hr.pow k) hθ dθ hC
  have htravel := angular_confinement hΩ pΩ hz ht (hr.pow k) hθ dθ
  let F (t : ℝ) := Real.log (r t) - D * θ t
  let v (t : ℝ) := r t ^ k * (R (θ t) - D * Ω (θ t))
  have hc : ContinuousOn F (Icc 0 T) :=
    (hr.log fun t h => (hn t h).ne').sub (continuousOn_const.mul hθ)
  have dF (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt F (v t) t := by
    convert! (hd t h).2.fun_sub ((dθ t h).const_mul D) using 1
    unfold v
    ring
  obtain ⟨t, h, hslope⟩ := exists_hasDerivAt_eq_slope F v ht hc dF
  have hv : v t ≤ 0 := by
    unfold v
    rw [hsign t h]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hn t (Ioo_subset_Icc_self h)).le k)
      (sub_nonpos.mpr (hb (θ t)))
  have hdrop : F T - F 0 ≤ 0 := by
    rw [sub_zero, eq_div_iff ht.ne'] at hslope
    exact hslope ▸ mul_nonpos_of_nonpos_of_nonneg hv ht.le
  have hturn : D * (θ T - θ 0) ≤ C * (2 * Real.pi) := by
    apply (le_abs_self _).trans
    rw [abs_mul, hD]
    exact mul_le_mul_of_nonneg_left htravel hC
  have hl : Real.log (r T) ≤ C * (2 * Real.pi) + Real.log (r 0) := by
    unfold F at hdrop
    linarith only [hdrop, hturn]
  simpa only [Real.exp_add, Real.exp_log (hn 0 (left_mem_Icc.mpr ht.le))] using
    (Real.log_le_iff_le_exp (hn T (right_mem_Icc.mpr ht.le))).mp hl

/-- If an invariant ray exists and the radial rate is bounded above by a
constant times the absolute angular rate, the origin is Lyapunov stable. -/
theorem lyapunov_of_ray_bound {P Q : Component} {k : ℕ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))
    (hz : ∃ θ, angular P Q θ = 0)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, radial P Q θ ≤ C * |angular P Q θ|) :
    Lyapunov (field P Q) := by
  obtain ⟨C, hC, hb⟩ := hbound
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  have h0 : field P Q 0 = 0 :=
    Prod.ext (by simpa using hP 0 0 0) (by simpa using hQ 0 0 0)
  apply lyapunov_of_bound hv (Real.exp_pos (C * (2 * Real.pi)))
  intro z T ht sol
  by_cases hinit : z 0 = 0
  · have hlast : z T = 0 :=
      sol.unique (Segment.const h0 T) hv (Or.inl hinit) (right_mem_Icc.mpr ht)
    simp [hlast, hinit]
  have hn (t : ℝ) (h : t ∈ Icc 0 T) : 0 < length2 (z t) :=
    length2_pos (sol.ne_zero hv h0 hinit h)
  rcases ht.eq_or_lt with rfl | ht'
  · exact le_mul_of_one_le_left (length2_pos hinit).le
      (Real.one_le_exp_iff.mpr (mul_nonneg hC Real.two_pi_pos.le))
  obtain ⟨θ, hθ, _, hd⟩ := polar_lift hP hQ hp.continuous hq.continuous ht' sol.solves hn
  have hr : ContinuousOn (fun t => length2 (z t)) (Icc 0 T) :=
    continuous_radius.comp_continuousOn sol.1
  exact ray_radius_bound (k := k) (contDiff_angular hp hq) (periodic_angular P Q)
    hz hC hb ht' hr hn hθ hd

end PlanarHgas
