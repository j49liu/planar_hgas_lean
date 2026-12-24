import PlanarHgas.Attraction
import PlanarHgas.Continuation
import PlanarHgas.Estimates

/-! Lyapunov stability in the absence of invariant rays, including zero turn integral. -/

namespace PlanarHgas
open Set

variable {P Q : Component} {k : ℕ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))
    (hne : ∀ θ, angular P Q θ ≠ 0)

include hP hQ hp hq hne

-- The mean value theorem gives the change in log radius up to a bounded
-- correction. Applying rotation_potential to −R detects strict growth.
theorem turn_rate :
    ∃ M c : ℝ, 0 ≤ M ∧ (0 < c ↔ 0 < turnIntegral P Q) ∧
      ∀ (z : ℝ → Plane) (T : ℝ), 0 < T → Segment (field P Q) z T →
        (∀ t ∈ Icc 0 T, 0 < length2 (z t)) →
        ∃ t ∈ Ioo 0 T, |Real.log (length2 (z T)) - Real.log (length2 (z 0)) -
          length2 (z t) ^ k * c * T| ≤ M := by
  obtain ⟨G, f, M, d, dG, hM, hRate, hsign⟩ := rotation_potential
    (R := fun θ => -radial P Q θ) (continuous_radial hp.continuous hq.continuous).neg
    (continuous_angular hp.continuous hq.continuous)
    (fun θ => congrArg Neg.neg (periodic_radial P Q θ)) (periodic_angular P Q) hne
  let c := -d
  have hc : 0 < c ↔ 0 < turnIntegral P Q := by
    unfold c turnIntegral
    rw [neg_pos, hsign]
    simp_rw [neg_div]
    rw [intervalIntegral.integral_neg, neg_neg_iff_pos]
  have hrate (θ : ℝ) : radial P Q θ + angular P Q θ * f θ = c := by
    unfold c
    linarith only [hRate θ]
  have hm := (abs_nonneg _).trans (hM 0)
  refine ⟨M + M, c, add_nonneg hm hm, hc, ?_⟩
  intro z T ht sol hn
  let r (t : ℝ) := length2 (z t)
  have hr : ContinuousOn r (Icc 0 T) := continuous_radius.comp_continuousOn sol.1
  obtain ⟨θ, hθ, _, hd⟩ := polar_lift hP hQ hp.continuous hq.continuous ht sol.solves hn
  let L (t : ℝ) := Real.log (r t) + G (θ t)
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun u => (dG u).continuousAt
  have hL : ContinuousOn L (Icc 0 T) :=
    (hr.log fun t h => (hn t h).ne').add (hG.comp_continuousOn hθ)
  have hder (t) (h : t ∈ Ioo 0 T) : HasDerivAt L (r t ^ k * c) t := by
    obtain ⟨dθ, dr⟩ := hd t h
    rw [← hrate (θ t)]
    convert! dr.fun_add ((dG (θ t)).comp t dθ) using 1
    unfold r length2
    ring
  obtain ⟨t, h, he⟩ := exists_hasDerivAt_eq_slope L (fun t => r t ^ k * c) ht hL hder
  rw [sub_zero, eq_div_iff ht.ne'] at he
  refine ⟨t, h, ?_⟩
  change |Real.log (r T) - Real.log (r 0) - r t ^ k * c * T| ≤ M + M
  rw [he]
  unfold L
  calc
    _ = |G (θ 0) - G (θ T)| := by congr 1; ring
    _ ≤ M + M := (abs_sub _ _).trans (add_le_add (hM _) (hM _))

/-- For a homogeneous field with nonvanishing angular velocity, the origin
is Lyapunov stable exactly when the log radius does not increase over a turn. -/
theorem rotating_lyapunov_iff : Lyapunov (field P Q) ↔ turnIntegral P Q ≤ 0 := by
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  have hv0 : field P Q 0 = 0 :=
    Prod.ext (by simpa using hP 0 0 0) (by simpa using hQ 0 0 0)
  obtain ⟨M, c, hm, hsgn, rate⟩ := turn_rate hP hQ hp hq hne
  constructor
  · intro hs
    by_contra! hi
    have hc := hsgn.mpr hi
    obtain ⟨A, hgrowth⟩ := polar_growth hP hQ hp hq hne hi.le
    -- A small nonzero trajectory stays in the unit ball and exists for all forward times.
    obtain ⟨δ, hd, hb⟩ := hs 1 zero_lt_one
    let p : Plane := (δ / 2, 0)
    have hp0 : length2 p = δ / 2 := by simp [p, length2, radius, Real.sqrt_sq (half_pos hd).le]
    have small := hb p (hp0.trans_lt (half_lt_self hd))
    have complete := lifetime_of_bounded hv (p := p) (B := 1)
      (fun t h => (norm_le_length2 _).trans (small t h).le)
    let z := trajectory (field P Q) p
    have h0 : z 0 = p := trajectory_zero hv p
    have hr0 : 0 < length2 (z 0) := by rw [h0, hp0]; exact half_pos hd
    have hz : z 0 ≠ 0 := by intro he; simp [he] at hr0
    have seg (T : ℝ) (ht : 0 ≤ T) : Segment (field P Q) z T :=
      trajectory_segment hv (complete T ht)
    have pos (T : ℝ) (ht : 0 ≤ T) : 0 < length2 (z T) :=
      length2_pos ((seg T ht).ne_zero hv hv0 hz (right_mem_Icc.mpr ht))
    -- The positive lower bound on the radius forces at least linear growth
    -- of the corrected logarithm for arbitrarily long times.
    let ε := Real.exp (-A) * length2 (z 0)
    have hε : 0 < ε := mul_pos (Real.exp_pos _) hr0
    have low (t : ℝ) (ht : 0 < t) : ε ≤ length2 (z t) :=
      hgrowth _ _ t ht (seg t ht.le).solves (fun u hu => pos u hu.1)
    let C := ε ^ k * c
    have hC : 0 < C := mul_pos (pow_pos hε k) hc
    obtain ⟨T, hT⟩ := exists_gt (max 0 ((M - Real.log (length2 (z 0))) / C))
    obtain ⟨ht, htime⟩ := max_lt_iff.mp hT
    have hbig := (div_lt_iff₀' hC).mp htime
    obtain ⟨t, h, he⟩ := rate z T ht (seg T ht.le) (fun u hu => pos u hu.1)
    have hprod : C * T ≤ length2 (z t) ^ k * c * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hε.le (low t h.1) k) hc.le) ht.le
    have hlog : Real.log (length2 (z T)) ≤ 0 :=
      Real.log_nonpos (pos T ht.le).le (small T (complete T ht.le)).le
    linarith only [hlog, (abs_le.mp he).1, hbig, hprod]
  · intro hi
    have hc : c ≤ 0 := le_of_not_gt fun h => not_lt_of_ge hi (hsgn.mp h)
    refine lyapunov_of_bound hv (Real.exp_pos M) ?_
    intro z T ht sol
    by_cases hz : z 0 = 0
    · have he : z T = 0 := sol.unique (Segment.const hv0 T) hv (Or.inl hz) (right_mem_Icc.mpr ht)
      simp [he, hz]
    rcases ht.eq_or_lt with rfl | ht
    · exact le_mul_of_one_le_left (length2_pos hz).le (Real.one_le_exp_iff.mpr hm)
    have pos (t : ℝ) (h : t ∈ Icc 0 T) := length2_pos (sol.ne_zero hv hv0 hz h)
    obtain ⟨t, h, he⟩ := rate z T ht sol pos
    have hdec : length2 (z t) ^ k * c * T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (pos t (Ioo_subset_Icc_self h)).le _) hc) ht.le
    have hl : Real.log (length2 (z T)) ≤ M + Real.log (length2 (z 0)) := by
      linarith only [hdec, (abs_le.mp he).2]
    simpa only [Real.exp_add, Real.exp_log (length2_pos hz)] using
      (Real.log_le_iff_le_exp (pos T (right_mem_Icc.mpr ht.le))).mp hl

end PlanarHgas
