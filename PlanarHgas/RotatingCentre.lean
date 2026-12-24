import PlanarHgas.PeriodicOrbit
import PlanarHgas.RotatingStability
import PlanarHgas.Criterion
import PlanarHgas.ReturnRadius
import PlanarHgas.TurnTime

/-! A vanishing turn integral characterizes centres on the rotating branch. -/
namespace PlanarHgas
open Set Real

variable {P Q : Component} {k : ℕ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))

include hP hQ hp hq

/-- A small solution exists forever and stays away from zero. It completes
a turn in finite physical time and returns to the same point. -/
theorem centre_of_zero_turn (hne : ∀ θ, angular P Q θ ≠ 0) (hi : turnIntegral P Q = 0) :
    Centre (field P Q) := by
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  have hv0 : field P Q 0 = 0 :=
    Prod.ext (by simpa using hP 0 0 0) (by simpa using hQ 0 0 0)
  have hs := (rotating_lyapunov_iff hP hQ hp hq hne).mpr hi.le
  obtain ⟨δ, hδ, hb⟩ := hs 1 zero_lt_one
  refine ⟨hv0, δ, hδ, ?_⟩
  intro p hnep hsmall
  have hf := lifetime_of_bounded hv (p := p) (B := 1)
    (fun t h => (norm_le_length2 _).trans (hb p hsmall t h).le)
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
  have hreg : field P Q p ≠ 0 := by
    have hrepr := h0.symm.trans (hz 0 (left_mem_Icc.mpr ht.le))
    rw [hrepr]
    intro h
    have e₁ : P (r 0 * cos (θ 0)) (r 0 * sin (θ 0)) = 0 := congrArg Prod.fst h
    have e₂ : Q (r 0 * cos (θ 0)) (r 0 * sin (θ 0)) = 0 := congrArg Prod.snd h
    rw [hP] at e₁
    rw [hQ] at e₂
    have hn := pow_ne_zero (k+1) (pos 0 le_rfl).ne'
    exact hne (θ 0) (by simp [angular, (mul_eq_zero.mp e₁).resolve_left hn,
      (mul_eq_zero.mp e₂).resolve_left hn])
  apply periodicOrbit_of_return hv hreg hf hs'.1
  change z s = p
  apply Eq.trans _ h0
  rw [hz s (Ioo_subset_Icc_self hs'), hz 0 (left_mem_Icc.mpr ht.le), hrs]
  rcases he with he | he <;> simp [he, cos_sub_two_pi, sin_sub_two_pi]

/-- A periodic solution cannot have a nonzero average logarithmic rate. -/
theorem zero_turn_of_periodic (hne : ∀ θ, angular P Q θ ≠ 0)
    {p : Plane} (hn : p ≠ 0) (h : PeriodicOrbit (field P Q) p) : turnIntegral P Q = 0 := by
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  have hv0 : field P Q 0 = 0 :=
    Prod.ext (by simpa using hP 0 0 0) (by simpa using hQ 0 0 0)
  have hi : 0 ≤ turnIntegral P Q := le_of_not_gt fun hi =>
    h.not_gas hv hn (gas_of_polar_test hP hQ hp hq (Or.inr ⟨hne, hi⟩))
  refine hi.eq_or_lt.elim Eq.symm (fun hpos => False.elim ?_)
  obtain ⟨M, c, _, hsgn, rate⟩ := turn_rate hP hQ hp hq hne
  obtain ⟨A, hg⟩ := polar_growth hP hQ hp hq hne hi
  have hc := hsgn.mpr hpos
  let z := trajectory (field P Q) p
  have h0 : z 0 = p := trajectory_zero hv p
  have hz : z 0 ≠ 0 := h0.symm ▸ hn
  have seg (T : ℝ) (ht : 0 ≤ T) : Segment (field P Q) z T :=
    trajectory_segment hv (h.2.1 T ht)
  have pos (T : ℝ) (ht : 0 ≤ T) : 0 < length2 (z T) :=
    length2_pos ((seg T ht).ne_zero hv hv0 hz (right_mem_Icc.mpr ht))
  let ε := exp (-A) * length2 (z 0)
  have he : 0 < ε := mul_pos (exp_pos _) (pos 0 le_rfl)
  have hC := mul_pos (pow_pos he k) hc
  obtain ⟨T, hT, ht, hret⟩ := h.returns hv (M / (ε ^ k * c))
  obtain ⟨t, htime, hb⟩ := rate z T ht (seg T ht.le) (fun u hu => pos u hu.1)
  have hlow : ε ≤ length2 (z t) :=
    hg _ _ t htime.1 (seg t htime.1.le).solves (fun u hu => pos u hu.1)
  have hbig := ((div_lt_iff₀' hC).mp hT).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ he.le hlow k) hc.le) ht.le)
  rw [show z T = z 0 from hret.trans h0.symm, sub_self, zero_sub, abs_neg] at hb
  exact (not_le_of_gt hbig) ((le_abs_self _).trans hb)

end PlanarHgas
