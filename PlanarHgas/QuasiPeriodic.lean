import PlanarHgas.QuasiPeriodicTime
import PlanarHgas.QuasiCover
import PlanarHgas.QuasiGauge
import PlanarHgas.PeriodicOrbit

/-! Periodic orbits of rotating quasi-homogeneous fields with
zero integral over one turn of the auxiliary tangent field. -/

namespace PlanarHgas.Quasi
open Set Real

variable {p q δ : ℕ} {P Q : Component} {u v : ℝ → ℝ} {L : ℝ} {z : Plane}

/-- A zero logarithmic increment bounds the weighted radius above and
away from zero. The solution therefore exists through a full turn and
returns to its initial point in finite physical time. -/
theorem periodic_of_zero_turn (hp : 0 < p) (hq : 0 < q)
    (hP : Weight p q ↑(p+δ) P) (hQ : Weight p q ↑(q+δ) Q)
    (lift : Lift p q δ P Q u v) (h : Turn p q u v L)
    (pu : Function.Periodic u L) (pv : Function.Periodic v L)
    (hr : Rotating p q P Q) (hi : turn p q P Q u v L = 0) (hz : z ≠ 0) :
    PeriodicOrbit (field P Q) z := by
  let R := rad p q P Q u v
  let Ω := ang p q P Q u v
  have huv := h.smooth.1.continuous.prodMk h.smooth.2.continuous
  have hR : Continuous R := ((weight_N hp hq hP hQ).continuous.comp huv).div_const _
  have hΩ : Continuous Ω := ((weight_K hP hQ).continuous.comp huv).div_const _
  have pR : Function.Periodic R L := by
    intro t
    simp only [R, rad, pu t, pv t]
  have pΩ : Function.Periodic Ω L := by
    intro t
    simp only [Ω, ang, pu t, pv t]
  have hne (t : ℝ) : Ω t ≠ 0 :=
    div_ne_zero (hr _ _ (h.onS hp hq t)) (by positivity)
  obtain ⟨F,M,pF,hM,dF⟩ := zero_turn_potential h.pos hR hΩ pR pΩ hne hi
  let V := field P Q
  let w := trajectory V z
  let r (t : ℝ) := gauge p q (w t)
  have hv : ContDiff ℝ 1 V := hP.smooth.prodMk hQ.smooth
  have hv0 : V 0 = 0 := by
    have h₁ := hP.scale 0 0 0
    have h₂ := hQ.scale 0 0 0
    simp only [mul_zero, zero_pow (by omega : p+δ ≠ 0),
      zero_pow (by omega : q+δ ≠ 0), zero_mul] at h₁ h₂
    exact Prod.ext h₁ h₂
  have hw : w 0 = z := trajectory_zero hv z
  have hwne : w 0 ≠ 0 := hw.trans_ne hz
  have pos (T : ℝ) (ht : T ∈ lifetime V z) : ∀ t ∈ Icc 0 T, 0 < r t := by
    intro t hmem
    exact gauge_pos hp hq ((trajectory_segment hv ht).ne_zero hv hv0 hwne hmem)
  have h0 : 0 < r 0 := gauge_pos hp hq hwne
  -- The same oscillation bound applies to every lift, regardless of
  -- the choice of initial angle.
  have bounds (T : ℝ) (ht : T ∈ lifetime V z) :
      exp (-M) * r 0 ≤ r T ∧ r T ≤ exp M * r 0 := by
    suffices he : ∃ a b, r T = exp (F a - F b) * r 0 by
      obtain ⟨a,b,he⟩ := he
      obtain ⟨hl,hu⟩ := abs_le.mp (hM a b)
      rw [he]
      exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr hl) h0.le,
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) h0.le⟩
    rcases ht.1.eq_or_lt with rfl | hT
    · exact ⟨0,0,by simp⟩
    have sol := trajectory_segment hv ht
    obtain ⟨θ,hθ,_,hd⟩ := lift w T hT sol (pos T ht)
    exact ⟨θ T, θ 0, gauge_increment (k := δ) (r := r) hne dF hT
      ((gauge_continuous hp hq).comp_continuousOn sol.1) (pos T ht) hθ hd⟩
  have hf : ∀ t : ℝ, 0 ≤ t → t ∈ lifetime V z := by
    let B := exp M * r 0
    apply lifetime_of_bounded hv (B := max (B ^ p) (B ^ q))
    intro t ht
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hc := gauge_coordinates hp hq (w t)
    have hpow := pow_le_pow_left₀ (pos t ht t (right_mem_Icc.mpr ht.1)).le (bounds t ht).2
    exact max_le_max (hc.1.trans (hpow p)) (hc.2.trans (hpow q))
  obtain ⟨T,ht,hturn⟩ := full_turn_time h.pos δ hΩ pΩ hne (mul_pos (exp_pos (-M)) h0)
  have hT := hf T ht.le
  have sol := trajectory_segment hv hT
  obtain ⟨θ,hθ,hcoord,hd⟩ := lift w T ht sol (pos T hT)
  obtain ⟨s,hs,he⟩ := hturn θ r (fun t hmem => (bounds t (hf t hmem.1.le)).1)
    hθ (fun t hmem => (hd t hmem).1)
  have ret (f : ℝ → ℝ) (pf : Function.Periodic f L) : f (θ s) = f (θ 0) := by
    rcases he with he | he
    · rw [he, pf]
    · rw [he, pf.sub_eq]
  have hrs : r s = r 0 := by
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2.le
    have ee := gauge_increment (k := δ) (r := r) hne dF hs.1
      (((gauge_continuous hp hq).comp_continuousOn sol.1).mono hsub)
      (fun t hmem => pos T hT t (hsub hmem)) (hθ.mono hsub)
      (fun t hmem => hd t ⟨hmem.1,hmem.2.trans hs.2⟩)
    rw [ee, ret F pF, sub_self, exp_zero, one_mul]
  have hwrepr (t) (hmem : t ∈ Icc 0 T) :
      w t = (r t ^ p * u (θ t), r t ^ q * v (θ t)) :=
    Prod.ext (hcoord t hmem).1 (hcoord t hmem).2
  have hreg : V z ≠ 0 := by
    rw [hw.symm.trans (hwrepr 0 (left_mem_Icc.mpr ht.le))]
    intro hzero
    have hx : P (r 0 ^ p * u (θ 0)) (r 0 ^ q * v (θ 0)) = 0 := congrArg Prod.fst hzero
    have hy : Q (r 0 ^ p * u (θ 0)) (r 0 ^ q * v (θ 0)) = 0 := congrArg Prod.snd hzero
    rw [hP.scale] at hx
    rw [hQ.scale] at hy
    exact hr _ _ (h.onS hp hq (θ 0)) (by
      simp [K,(mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ h0.ne'),
        (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ h0.ne')])
  apply periodicOrbit_of_return hv hreg hf hs.1
  change w s = z
  apply Eq.trans _ hw
  rw [hwrepr s (Ioo_subset_Icc_self hs), hwrepr 0 (left_mem_Icc.mpr ht.le), hrs, ret u pu, ret v pv]

end PlanarHgas.Quasi
