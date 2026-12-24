import PlanarHgas.LocalAttraction

/-! A centre surrounds the origin in the angular sense. On each nearby
orbit a continuous strict angular sweep of one full turn returns to the
starting point. -/
namespace PlanarHgas
open Set Real

def Surrounds (V : Plane → Plane) (p : Plane) :=
  ∃ (T : ℝ) (θ : ℝ → ℝ), 0 < T ∧ trajectory V p T = p ∧
    ContinuousOn θ (Icc 0 T) ∧ InjOn θ (Icc 0 T) ∧
    (θ T = θ 0 + 2*π ∨ θ T = θ 0 - 2*π) ∧
    ∀ t ∈ Icc 0 T, ∃ r : ℝ, 0 < r ∧ trajectory V p t = (r*cos (θ t),r*sin (θ t))

private theorem injective_angle {θ v : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (v t) t)
    (hn : ∀ t ∈ Ioo 0 T, v t ≠ 0) : InjOn θ (Icc 0 T) := by
  have ne {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (h : a < b) :
      θ a ≠ θ b := by
    have sub := Ioo_subset_Ioo ha.1 hb.2
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope θ _ h
      (hc.mono (Icc_subset_Icc ha.1 hb.2)) (fun t ht => hd t (sub ht))
    intro eq
    exact hn t (sub ht) (by simpa [eq] using he)
  intro a ha b hb eq
  exact le_antisymm (le_of_not_gt fun h => ne hb ha h eq.symm)
    (le_of_not_gt fun h => ne ha hb h eq)

theorem centre_surrounds {P Q : Component} {k : ℕ}
    (hP : ∀ r x y : ℝ, P (r*x) (r*y) = r^(k+1)*P x y)
    (hQ : ∀ r x y : ℝ, Q (r*x) (r*y) = r^(k+1)*Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))
    (hc : Centre (field P Q)) {p : Plane} (hnep : p ≠ 0) :
    Surrounds (field P Q) p := by
  obtain ⟨hne,hi⟩ := (centre_iff hP hQ hp hq).mp hc
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  have hv0 := hc.1
  have hs := (rotating_lyapunov_iff hP hQ hp hq hne).mpr hi.le
  have hscale : Scales (field P Q) k := fun r _ z => Prod.ext (hP r z.1 z.2) (hQ r z.1 z.2)
  have hf := hs.complete_of_scales hv hscale p
  let z := trajectory (field P Q) p
  let r (t : ℝ) := length2 (z t)
  have h0 : z 0 = p := trajectory_zero hv p
  have hinit : z 0 ≠ 0 := h0.symm ▸ hnep
  have sol (t : ℝ) (ht : 0 ≤ t) : Segment (field P Q) z t :=
    trajectory_segment hv (hf t ht)
  have pos (t : ℝ) (ht : 0 ≤ t) : 0 < r t :=
    length2_pos ((sol t ht).ne_zero hv hv0 hinit (right_mem_Icc.mpr ht))
  obtain ⟨M, hg⟩ := polar_growth hP hQ hp hq hne hi.ge
  have heps := mul_pos (exp_pos (-M)) (pos 0 le_rfl)
  obtain ⟨T, ht, hturn⟩ := turn_time k (continuous_angular hp.continuous hq.continuous)
    (periodic_angular P Q) hne heps
  obtain ⟨θ, hθ, hc, hd⟩ := polar_lift hP hQ hp.continuous hq.continuous ht (sol T ht.le).solves
    (fun t h => pos t h.1)
  obtain ⟨s, hs', he⟩ := hturn θ r
    (fun t h => hg _ _ _ h.1 (sol t h.1.le).solves (fun u hu => pos u hu.1))
    hθ (fun t h => (hd t h).1)
  have hr : ContinuousOn r (Icc 0 T) := continuous_radius.comp_continuousOn (sol T ht.le).1
  have hrs := radius_after_turn (k := k) hp hq hne hi hs'.1
    (hr.mono (Icc_subset_Icc_right hs'.2.le)) (fun t h => pos t h.1)
    (hθ.mono (Icc_subset_Icc_right hs'.2.le))
    (fun t h => hd t ⟨h.1, h.2.trans hs'.2⟩) he
  have hz (t : ℝ) (h : t ∈ Icc 0 T) : z t = (r t * cos (θ t), r t * sin (θ t)) :=
    Prod.ext (hc t h).1 (hc t h).2

  have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs'.2.le
  refine ⟨s,θ,hs'.1,?_,hθ.mono sub,?_,he,?_⟩
  · change z s = p
    apply Eq.trans _ h0
    rw [hz s (Ioo_subset_Icc_self hs'), hz 0 (left_mem_Icc.mpr ht.le), hrs]
    rcases he with he | he <;> simp [he,cos_sub_two_pi,sin_sub_two_pi]
  · exact injective_angle (v := fun t => r t ^ k * angular P Q (θ t))
      (hθ.mono sub) (fun t h => (hd t ⟨h.1,h.2.trans hs'.2⟩).1)
      (fun t h => mul_ne_zero (pow_ne_zero k (pos t h.1.le).ne') (hne _))
  · exact fun t h => ⟨_,pos t h.1,hz t (sub h)⟩

theorem dense_centre_surrounds {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ)
    (hc : Centre (field (dense d a) (dense d b))) (p : Plane) (hp : p ≠ 0) :
    Surrounds (field (dense d a) (dense d b)) p := by
  cases d with
  | zero => exact (lt_irrefl _ hd).elim
  | succ k =>
    exact centre_surrounds (dense_homogeneous _ a) (dense_homogeneous _ b)
      (dense_smooth _ a) (dense_smooth _ b) hc hp

end PlanarHgas
