import PlanarHgas.QuasiGauge
import PlanarHgas.QuasiRay
import PlanarHgas.QuasiCover
import PlanarHgas.QuasiLift

/-! Quasi-homogeneous stability in physical time. -/
namespace PlanarHgas.Quasi
open Set Filter Topology

variable {p q δ : ℕ} {P Q : Component} {u v : ℝ → ℝ} {L : ℝ}

-- Attraction gives a segment with terminal gauge below any positive bound.
private theorem small_endpoint {V : Plane → Plane} (hp : 0 < p) (hq : 0 < q)
    (hV : ContDiff ℝ 1 V) (h0 : V 0 = 0) (h : GAS V) {x y ε : ℝ}
    (hx : OnS p q x y) (he : 0 < ε) :
    ∃ (z : ℝ → Plane) (T : ℝ), 0 < T ∧ Segment V z T ∧ z 0 = (x,y) ∧
      (∀ t ∈ Icc 0 T, 0 < gauge p q (z t)) ∧ gauge p q (z T) < ε := by
  let z := trajectory V (x,y)
  have hlim : Tendsto (fun t => gauge p q (z t)) atTop (𝓝 0) := by
    simpa only [gauge_zero hp hq, Function.comp_def] using
      ((gauge_continuous hp hq).tendsto 0).comp (h.2.2 (x,y))
  obtain ⟨T,ht,hs⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds he))).exists
  have sol : Segment V z T := trajectory_segment hV (h.2.1 _ T ht.le)
  have hi : z 0 = (x,y) := trajectory_zero hV _
  have hn : z 0 ≠ 0 := by
    intro heq
    have := gauge_on_circle hx
    rw [← hi, heq, gauge_zero hp hq] at this
    exact zero_ne_one this
  exact ⟨z,T,ht,sol,hi,fun _ ht' => gauge_pos hp hq (sol.ne_zero hV h0 hn ht'),hs⟩

theorem gas_iff_lift (hp : 0 < p) (hq : 0 < q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (h : Turn p q u v L) (pu : Function.Periodic u L) (pv : Function.Periodic v L)
    (lift : Lift p q δ P Q u v) :
    GAS (field P Q) ↔ AngularTest p q P Q u v L := by
  have hV : ContDiff ℝ 1 (field P Q) := hP.smooth.prodMk hQ.smooth
  have h0 : field P Q 0 = 0 := by
    have h₁ : P 0 0 = 0 := by
      simpa [zero_pow hp.ne',zero_pow hq.ne',zero_pow (show p + δ ≠ 0 by omega)]
        using hP.scale 0 0 0
    have h₂ : Q 0 0 = 0 := by
      simpa [zero_pow hp.ne',zero_pow hq.ne',zero_pow (show q + δ ≠ 0 by omega)]
        using hQ.scale 0 0 0
    exact Prod.ext h₁ h₂
  have gc := gauge_continuous hp hq
  have hc := h.smooth.1.prodMk h.smooth.2
  have hR : Continuous (rad p q P Q u v) :=
    ((weight_N hp hq hP hQ).continuous.comp hc.continuous).div_const _
  have hΩ : ContDiff ℝ 1 (ang p q P Q u v) :=
    ((weight_K hP hQ).smooth.comp hc).div_const _
  have pR : Function.Periodic (rad p q P Q u v) L := by
    intro t; simp only [rad, pu t, pv t]
  have pΩ : Function.Periodic (ang p q P Q u v) L := by
    intro t; simp only [ang, pu t, pv t]
  refine ⟨fun hg => ?_, fun ht => gas_of_decay hp hq hV h0
    (decay_of_lift gc lift h.pos hR hΩ pR pΩ ht)⟩
  by_cases hz : ∃ a, ang p q P Q u v a = 0
  · refine Or.inl ⟨hz, fun a ha => ?_⟩
    by_contra! hr
    obtain ⟨z,T,ht,sol,hi,hn,hs⟩ :=
      small_endpoint hp hq hV h0 hg (h.onS hp hq a) zero_lt_one
    exact hs.not_ge (ray_growth gc lift hΩ ht sol hn hi (h.onS hp hq a) ha hr)
  have hne := not_exists.mp hz
  refine Or.inr ⟨hne, ?_⟩
  by_contra! hi
  obtain ⟨M,hb⟩ := growth_of_lift gc lift h.pos hR hΩ.continuous pR pΩ hne hi
  obtain ⟨z,T,ht,sol,he,hn,hs⟩ :=
    small_endpoint hp hq hV h0 hg (h.onS hp hq 0) (Real.exp_pos (-M))
  have hbound := hb z T ht sol hn
  rw [he,gauge_on_circle (h.onS hp hq 0),mul_one] at hbound
  exact hs.not_ge hbound

/-- The weighted-circle test, with no lift assumption. -/
theorem gas_iff_weighted_test (hp : 0 < p) (hq : 0 < q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (h : Turn p q u v L) (pu : Function.Periodic u L) (pv : Function.Periodic v L)
    (cover : ∀ x y, OnS p q x y → ∃ t, u t = x ∧ v t = y) :
    GAS (field P Q) ↔
      (¬ Rotating p q P Q ∧ ∀ x y, OnS p q x y → K p q P Q x y = 0 → N p q P Q x y < 0) ∨
      (Rotating p q P Q ∧ turn p q P Q u v L < 0) := by
  have hrot : (∀ t, ang p q P Q u v t ≠ 0) ↔ Rotating p q P Q := by
    simp only [ang, div_ne_zero_iff]
    refine ⟨fun hr x y hxy => ?_, fun hr t => ⟨hr _ _ (h.onS hp hq t), by positivity⟩⟩
    obtain ⟨t,rfl,rfl⟩ := cover x y hxy
    exact (hr t).1
  have hz : (∃ t, ang p q P Q u v t = 0) ↔ ¬ Rotating p q P Q := by
    rw [← hrot]
    simp
  rw [gas_iff_lift hp hq hP hQ h pu pv (polar_lift hp hq hP hQ h cover), AngularTest, hz, hrot]
  refine or_congr (and_congr_right fun _ => ?_) Iff.rfl
  have ht (t : ℝ) : ang p q P Q u v t = 0 ↔ K p q P Q (u t) (v t) = 0 :=
    div_eq_zero_iff.trans (or_iff_left (by positivity))
  have hr (t : ℝ) : rad p q P Q u v t < 0 ↔ N p q P Q (u t) (v t) < 0 := by
    rw [rad,div_lt_iff₀ (by positivity),zero_mul]
  simp only [ht,hr]
  refine ⟨fun g x y hxy => ?_, fun g t => g _ _ (h.onS hp hq t)⟩
  obtain ⟨t,rfl,rfl⟩ := cover x y hxy
  exact g t

theorem nonrotating_gas (hp : 0 < p) (hq : 0 < q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : ¬ Rotating p q P Q) :
    GAS (field P Q) ↔ ∀ x y, OnS p q x y → K p q P Q x y = 0 → N p q P Q x y < 0 := by
  obtain ⟨u,v,L,h,pu,pv,cover⟩ := exists_covering_turn hp hq
  simpa only [hr, not_false_eq_true, true_and, false_and, or_false] using
    gas_iff_weighted_test hp hq hP hQ h pu pv cover

theorem rotating_gas (hp : 0 < p) (hq : 0 < q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) :
    ∃ u v L, Turn p q u v L ∧ Function.Periodic u L ∧ Function.Periodic v L ∧
      (GAS (field P Q) ↔ turn p q P Q u v L < 0) := by
  obtain ⟨u,v,L,h,pu,pv,cover⟩ := exists_covering_turn hp hq
  exact ⟨u,v,L,h,pu,pv,by simpa [hr] using gas_iff_weighted_test hp hq hP hQ h pu pv cover⟩

end PlanarHgas.Quasi
