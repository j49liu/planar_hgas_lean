import PlanarHgas.PeriodicOrbit
import PlanarHgas.Confinement

/-! A nonstationary periodic orbit cannot lie on an invariant ray. -/

namespace PlanarHgas

open Set Real

/-- The angular rate of a homogeneous centre never vanishes. -/
theorem centre_no_ray {P Q : Component} {k : ℕ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))
    (hc : Centre (field P Q)) : ∀ α, angular P Q α ≠ 0 := by
  intro α hz
  obtain ⟨hv0, δ, hδ, horbit⟩ := hc
  obtain ⟨s, hs, hsδ⟩ := exists_between hδ
  let p : Plane := (s * cos α, s * sin α)
  have hlen : length2 p = s := by
    change sqrt ((s * cos α) ^ 2 + (s * sin α) ^ 2) = s
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hs.le]
  have hn : p ≠ 0 := by
    intro he
    rw [he, length2_zero] at hlen
    exact hs.ne hlen
  have hper := horbit p hn (hlen.trans_lt hsδ)
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  let z := trajectory (field P Q) p
  obtain ⟨T, _, ht, hend⟩ := hper.returns hv 0
  change z T = p at hend
  have hstart : z 0 = p := trajectory_zero hv p
  -- The return time T lies in the interior of the longer segment.
  have h2 : 0 < 2 * T := by positivity
  have ht' : T ∈ Ioo 0 (2 * T) := ⟨ht, by linarith⟩
  have sol : Segment (field P Q) z (2 * T) := trajectory_segment hv (hper.2.1 _ h2.le)
  have hpos (t : ℝ) (h : t ∈ Icc 0 (2 * T)) : 0 < length2 (z t) :=
    length2_pos (sol.ne_zero hv hv0 (hstart.symm ▸ hn) h)
  obtain ⟨θ, hθ, coords, hd⟩ :=
    polar_lift hP hQ hp.continuous hq.continuous h2 sol.solves hpos
  have hxy : p.1 = length2 p * cos (θ T) ∧ p.2 = length2 p * sin (θ T) := by
    rw [← hend]
    exact coords T (Ioo_subset_Icc_self ht')
  rw [hlen] at hxy
  have hx : cos (θ T) = cos α := mul_left_cancel₀ hs.ne' hxy.1.symm
  have hy : sin (θ T) = sin α := mul_left_cancel₀ hs.ne' hxy.2.symm
  have hzT : angular P Q (θ T) = 0 := by simpa only [angular, hx, hy] using hz
  have hr : ContinuousOn (fun t => length2 (z t)) (Icc 0 (2 * T)) :=
    continuous_radius.comp_continuousOn sol.1
  have hconst := angle_constant_at_zero (contDiff_angular hp hq) (hr.pow k) hθ
    (fun t h => (hd t h).1) ht' hzT
  -- Each coordinate has zero derivative somewhere on the first period.
  -- On the fixed ray, homogeneity transports each zero back to p.
  have vanishes (F : Component) (f : Plane → ℝ)
      (hF : ∀ r x y : ℝ, F (r * x) (r * y) = r ^ (k + 1) * F x y)
      (hfc : ContinuousOn (fun t => f (z t)) (Icc 0 T))
      (hfd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => f (z u)) (F (z t).1 (z t).2) t) :
      F p.1 p.2 = 0 := by
    obtain ⟨t, h, he⟩ := exists_hasDerivAt_eq_slope _ _ ht hfc hfd
    have ht2 := Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht'.2.le h)
    have ha : θ t = θ T := hconst ht2
    obtain ⟨h₁, h₂⟩ : (z t).1 = length2 (z t) * cos (θ t) ∧
      (z t).2 = length2 (z t) * sin (θ t) := coords t ht2
    rw [hend, hstart, sub_self, zero_div, h₁, h₂, hF, ha, hx, hy] at he
    have hzero := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hpos t ht2).ne')
    change F (s * cos α) (s * sin α) = 0
    rw [hF, hzero, mul_zero]
  have hsol := (sol.shorter ht'.2.le).solves
  exact hper.1 (Prod.ext
    (vanishes P Prod.fst hP hsol.1 (fun t h => (hsol.2.2 t h).1))
    (vanishes Q Prod.snd hQ hsol.2.1 (fun t h => (hsol.2.2 t h).2)))

end PlanarHgas
