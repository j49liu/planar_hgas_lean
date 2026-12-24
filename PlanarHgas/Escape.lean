import PlanarHgas.LocalBound
import PlanarHgas.LogDistance

/-! Unbounded amplification when angular speed vanishes to higher order.
As long as the radius is at most one, the angle stays in a compact subset
of the region with strictly positive radial rate. -/
namespace PlanarHgas
open Real Set

variable {R Ω : ℝ → ℝ} {a C D y ρ : ℝ} {k : ℕ}

private theorem trapped {r θ : ℝ → ℝ} {T : ℝ}
    (hR : Continuous R) (hc : 0 < C)
    (hb : ∀ x, |x-a| < D → |Ω x| ≤ C * |x-a| * |R x|)
    (hnz : ∀ x, |x-a| < D → x ≠ a → R x ≠ 0)
    (hy : y ≠ a) (hpos : 0 < R y) (hρ : ρ < 1)
    (hsmall : exp (log |y-a| + C * (-log ρ)) < D)
    (ht : 0 < T)
    (hr : ContinuousOn r (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 < r t) (hθ : ContinuousOn θ (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T, θ t ≠ a) (h₀ : θ 0 = y) (hr₀ : r 0 = ρ)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * Ω (θ t)) t ∧
      HasDerivAt (fun u => Real.log (r u)) (r t ^ k * R (θ t)) t)
    (hu : ∀ t ∈ Icc 0 T, r t ≤ 1) :
    ∀ t ∈ Icc 0 T, ρ ≤ r t ∧ 0 < R (θ t) ∧
      |θ t-a| ∈ Icc (exp (log |y-a| - C * (-log ρ))) (exp (log |y-a| + C * (-log ρ))) := by
  let K := C * (-log ρ)
  have hρp := (hn 0 (left_mem_Icc.mpr ht.le)).trans_eq hr₀
  have hK : 0 ≤ K := mul_nonneg hc.le (neg_nonneg.mpr (log_nonpos hρp.le hρ.le))
  let s := {x : ℝ | |x-a| < D ∧ 0 < R x}
  have op : IsOpen s := (isOpen_lt (continuous_id.sub continuous_const).abs
    continuous_const).inter (isOpen_lt continuous_const hR)
  have hy0 : 0 < |y-a| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hyD : |y-a| < D :=
    (exp_log hy0).symm.trans_lt ((exp_le_exp.mpr (le_add_of_nonneg_right hK)).trans_lt hsmall)
  have init : θ 0 ∈ s := h₀.symm ▸ (show y ∈ s from ⟨hyD, hpos⟩)
  have bound (t : ℝ) (h : t ∈ Icc 0 T) (hh : ∀ u ∈ Ico 0 t, θ u ∈ s) :
      ρ ≤ r t ∧ |θ t-a| ∈ Icc (exp (log |y-a| - K)) (exp (log |y-a| + K)) := by
    have hlog : abs (log |θ t-a| - log |y-a|) ≤ C * (log (r t) - log ρ) := by
      rw [← h₀, ← hr₀]
      rcases h.1.eq_or_lt with h | h'
      · simp [← h]
      have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right h.2
      apply log_distance (R := R) (Ω := Ω) (k := k) h' (hr.mono hs) (fun u hu => hn u (hs hu))
        (hθ.mono hs) (fun u hu => ha u (hs hu)) (fun u hu => hd u ⟨hu.1, hu.2.trans_le h.2⟩)
      intro u hu
      have hm := hh u ⟨hu.1.le, hu.2⟩
      simpa only [abs_of_pos hm.2] using hb (θ u) hm.1
    have htpos := hn t h
    have hlogpos := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hlog) hc
    have hlim := hlog.trans (show C * (log (r t) - log ρ) ≤ K from
      mul_le_mul_of_nonneg_left (by linarith [log_nonpos htpos.le (hu t h)]) hc.le)
    have hdpos := abs_pos.mpr (sub_ne_zero.mpr (ha t h))
    obtain ⟨hl,hu'⟩ := abs_le.mp hlim
    exact ⟨(log_le_log_iff hρp htpos).mp (sub_nonneg.mp hlogpos),
      (le_log_iff_exp_le hdpos).mp (by linarith), (log_le_iff_le_exp hdpos).mp (by linarith)⟩
  have stays (t : ℝ) (h : t ∈ Icc 0 T) : θ t ∈ s := by
    by_contra hout
    obtain ⟨u, hu', he, hbefore⟩ :=
      first_exit h.1 (hθ.mono (Icc_subset_Icc_right h.2)) op init hout
    have huT : u ∈ Icc 0 T := ⟨hu'.1.le, hu'.2.trans h.2⟩
    have hD := (bound u huT hbefore).2.2.trans_lt hsmall
    have hne := hnz _ hD (ha u huT)
    apply he
    refine ⟨hD, ?_⟩
    by_contra! hnpos
    have hrc := hR.comp_continuousOn (hθ.mono (Icc_subset_Icc_right huT.2))
    obtain ⟨v,hv,heq⟩ := intermediate_value_Icc' huT.1 hrc (show 0 ∈ Icc _ _ from ⟨hnpos,init.2.le⟩)
    exact (hbefore v ⟨hv.1, hv.2.lt_of_ne (by rintro rfl; exact hne heq)⟩).2.ne' heq
  intro t h
  have hh := bound t h fun u hu => stays u ⟨hu.1, hu.2.le.trans h.2⟩
  exact ⟨hh.1, (stays t h).2, hh.2⟩

/-- For a sufficiently close starting direction with positive radial rate,
the radius cannot remain at most one for an arbitrarily long time. -/
theorem escape_time (k : ℕ) (hp : 0 < ρ)
    (hR : Continuous R) (hc : 0 < C)
    (hb : ∀ x, |x-a| < D → |Ω x| ≤ C * |x-a| * |R x|)
    (hnz : ∀ x, |x-a| < D → x ≠ a → R x ≠ 0)
    (hy : y ≠ a) (hpos : 0 < R y) (hρ : ρ < 1)
    (hsmall : exp (log |y-a| + C * (-log ρ)) < D) :
    ∃ T > (0 : ℝ), ∀ r θ : ℝ → ℝ, ContinuousOn r (Icc 0 T) →
      (∀ t ∈ Icc 0 T, 0 < r t) → ContinuousOn θ (Icc 0 T) →
      (∀ t ∈ Icc 0 T, θ t ≠ a) → θ 0 = y → r 0 = ρ →
      (∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * Ω (θ t)) t ∧
        HasDerivAt (fun u => Real.log (r u)) (r t ^ k * R (θ t)) t) →
      ¬ (∀ t ∈ Icc 0 T, r t ≤ 1) := by
  let K := C * (-log ρ)
  let L := exp (log |y-a| - K)
  let U := exp (log |y-a| + K)
  have hK : 0 ≤ K := mul_nonneg hc.le (neg_nonneg.mpr (log_nonpos hp.le hρ.le))
  let S := Metric.closedBall a U ∩ {x | L ≤ |x-a|}
  have hs : IsCompact S := (isCompact_closedBall a U).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have mem (x : ℝ) (h : |x-a| ∈ Icc L U) : x ∈ S :=
    ⟨Metric.mem_closedBall.mpr (by rw [Real.dist_eq]; exact h.2), h.1⟩
  have hne : S.Nonempty := by
    have hy0 := exp_log (abs_pos.mpr (sub_ne_zero.mpr hy))
    exact ⟨y, mem y ⟨(exp_le_exp.mpr (sub_le_self _ hK)).trans_eq hy0,
      hy0.symm.trans_le (exp_le_exp.mpr (le_add_of_nonneg_right hK))⟩⟩
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne hR.abs.continuousOn
  have hxd : |x-a| < D := by
    rw [← Real.dist_eq]
    exact (Metric.mem_closedBall.mp hx.1).trans_lt hsmall
  have hxa := sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (exp_pos _) hx.2))
  have hA := mul_pos (pow_pos hp k) (abs_pos.mpr (hnz x hxd hxa))
  obtain ⟨T, hT⟩ := exists_gt (max 0 (-log ρ / (ρ ^ k * |R x|)))
  obtain ⟨ht,hT'⟩ := max_lt_iff.mp hT
  refine ⟨T, ht, ?_⟩
  intro r θ hr hn hθ ha h₀ hr₀ hd hu
  have bnd := trapped hR hc hb hnz hy hpos hρ hsmall ht hr hn hθ ha h₀ hr₀ hd hu
  obtain ⟨t, h, he⟩ := exists_hasDerivAt_eq_slope (fun u => log (r u))
    (fun u => r u ^ k * R (θ u)) ht (hr.log fun u h => (hn u h).ne') (fun u h => (hd u h).2)
  obtain ⟨hr', hpos', hd'⟩ := bnd t (Ioo_subset_Icc_self h)
  have hmin' : |R x| ≤ R (θ t) := by
    simpa only [abs_of_pos hpos'] using (show |R x| ≤ |R (θ t)| from hmin (mem _ hd'))
  have big := ((div_lt_iff₀' hA).mp hT').trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ hp.le hr' k) hmin' (abs_nonneg _) (pow_pos (hp.trans_le hr') k).le) ht.le)
  rw [hr₀, sub_zero, eq_div_iff ht.ne'] at he
  have hlog := log_nonpos (hn T (right_mem_Icc.mpr ht.le)).le (hu T (right_mem_Icc.mpr ht.le))
  linarith only [big, he, hlog]

end PlanarHgas
