import PlanarHgas.AnalyticRatio
import PlanarHgas.Confinement
import PlanarHgas.Continuation
import PlanarHgas.Escape

/-! Necessity of the invariant-ray bound for analytic angular and radial rates. -/
namespace PlanarHgas
open Set Real Filter Topology

variable {P Q : Component} {k : ℕ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))

include hP hQ hp hq

/-- Suppose the angular rate vanishes to higher order at a than the
radial rate. Lyapunov stability then forces a nonpositive radial rate
throughout some neighbourhood of a. -/
theorem nonpos_near_slow_ray (hs : Lyapunov (field P Q)) {a C D : ℝ}
    (hc : 0 < C) (hd : 0 < D)
    (hb : ∀ x, |x-a| < D → |angular P Q x| ≤ C * |x-a| * |radial P Q x|)
    (hnz : ∀ x, |x-a| < D → x ≠ a → radial P Q x ≠ 0) :
    ∀ᶠ x in 𝓝 a, radial P Q x ≤ 0 := by
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  have hv0 : field P Q 0 = 0 :=
    Prod.ext (by simpa using hP 0 0 0) (by simpa using hQ 0 0 0)
  have hR := continuous_radial hp.continuous hq.continuous
  have ha : angular P Q a = 0 := by
    have h := hb a (by simpa using hd)
    simpa using h
  obtain ⟨δ, hδ, small⟩ := hs 1 zero_lt_one
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨hρδ, hρ1⟩ := lt_min_iff.mp hρ'
  have hlocal : ∀ᶠ y in 𝓝[≠] a, radial P Q y ≤ 0 := by
    have hdist := Metric.ball_mem_nhds a (div_pos hd (exp_pos (C * (-log ρ))))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hdist] with y hy hy'
    have hya : y ≠ a := hy
    have hsmall : exp (log |y-a| + C * (-log ρ)) < D := by
      rw [exp_add, exp_log (abs_pos.mpr (sub_ne_zero.mpr hya))]
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      exact (lt_div_iff₀ (exp_pos _)).mp hy'
    by_contra! hpos
    obtain ⟨T, ht, escape⟩ := escape_time k hρ hR hc hb hnz hya hpos hρ1 hsmall
    let p : Plane := (ρ * cos y, ρ * sin y)
    have hlen : length2 p = ρ := by
      simp only [p, length2, radius, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hρ.le]
    have bound := small p (hlen.trans_lt hρδ)
    have complete := lifetime_of_bounded hv (p := p) (B := 1)
      (fun t h => (norm_le_length2 _).trans (bound t h).le)
    let z := trajectory (field P Q) p
    let r (t : ℝ) := length2 (z t)
    have h0 : z 0 = p := trajectory_zero hv p
    have hr0 : r 0 = ρ := (congrArg length2 h0).trans hlen
    have hne : z 0 ≠ 0 := by
      intro he
      exact hρ.ne (length2_zero.symm.trans ((congrArg length2 he.symm).trans hr0))
    have hangle : (z 0).1 * cos y + (z 0).2 * sin y = radius (z 0).1 (z 0).2 := by
      change _ = r 0
      rw [hr0, h0]
      dsimp only [p]
      linear_combination ρ * (cos_sq_add_sin_sq y)
    -- Lift slightly beyond T so that contact with the invariant ray
    -- even at T would force the angle to be constant by uniqueness.
    have hT : T < T + 1 := lt_add_one T
    have sol : Segment (field P Q) z (T+1) := trajectory_segment hv (complete _ (ht.trans hT).le)
    have pos (t : ℝ) (h : t ∈ Icc 0 (T+1)) : 0 < r t :=
      length2_pos (sol.ne_zero hv hv0 hne h)
    obtain ⟨θ, hθ0, hθ, _, derivs⟩ := polar_lift_from hP hQ hp.continuous hq.continuous
      (ht.trans hT) sol.solves pos hangle
    have hr : ContinuousOn r (Icc 0 (T+1)) := continuous_radius.comp_continuousOn sol.1
    have sub : Icc 0 T ⊆ Icc 0 (T+1) := Icc_subset_Icc_right hT.le
    refine escape r θ (hr.mono sub) (fun t h => pos t (sub h)) (hθ.mono sub)
      ?_ hθ0 hr0 (fun t h => derivs t ⟨h.1,h.2.trans hT⟩) (fun t h => (bound t (complete t h.1)).le)
    intro t h he
    rcases h.1.eq_or_lt with heq | ht'
    · exact hya (hθ0.symm.trans (heq.symm ▸ he))
    have eq := angle_constant_at_zero (contDiff_angular hp hq) (hr.pow k) hθ
      (fun u hu => (derivs u hu).1) (show t ∈ Ioo 0 (T + 1) from ⟨ht',h.2.trans_lt hT⟩)
      (he.symm ▸ ha)
    exact hya (hθ0.symm.trans ((eq (left_mem_Icc.mpr (ht.trans hT).le)).trans he))
  have hat : radial P Q a ≤ 0 := le_of_tendsto (hR.continuousWithinAt.tendsto) hlocal
  filter_upwards [eventually_nhdsWithin_iff.mp hlocal] with x hx
  by_cases he : x = a
  · exact he.symm ▸ hat
  · exact hx he

/-- Analyticity turns a failure of local domination into a strict order
gap at a zero. The escape argument rules out positive radial rates there. -/
theorem ray_bound_of_lyapunov
    (hR : ∀ a, AnalyticAt ℝ (radial P Q) a)
    (hΩ : ∀ a, AnalyticAt ℝ (angular P Q) a)
    (hs : Lyapunov (field P Q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, radial P Q x ≤ C * |angular P Q x| := by
  apply periodic_bound (periodic_radial P Q) (periodic_angular P Q)
  intro a
  rcases analytic_ratio (hR a) (hΩ a) with ⟨C, hc, hb⟩ | ⟨C, hc, hb⟩
  · exact ⟨C, hc, hb.mono fun _ h => (le_abs_self _).trans h⟩
  refine ⟨0, le_rfl, ?_⟩
  simp only [zero_mul]
  rcases (hR a).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · exact hz.mono fun _ h => h.le
  obtain ⟨D, hD, h⟩ := Metric.eventually_nhds_iff.mp (hb.and (eventually_nhdsWithin_iff.mp hn))
  apply nonpos_near_slow_ray hP hQ hp hq hs hc hD
  · exact fun x hx => (h (show dist x a < D by rwa [Real.dist_eq])).1
  · exact fun x hx hne => (h (show dist x a < D by rwa [Real.dist_eq])).2 hne

end PlanarHgas
