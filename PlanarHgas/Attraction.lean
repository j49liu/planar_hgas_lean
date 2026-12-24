import PlanarHgas.Trajectory

/-! Convergence in physical time. A trajectory must enter every sufficiently
small ball. Lyapunov stability keeps its tail inside the target ball. -/
namespace PlanarHgas
open Set Filter Topology

variable {V : Plane → Plane} {z : ℝ → Plane} {S T : ℝ}

theorem Segment.shift (h : Segment V z T) (hs : 0 ≤ S) :
    Segment V (fun t => z (t + S)) (T - S) := by
  constructor
  · apply h.1.comp (continuous_id.add continuous_const).continuousOn
    intro t ht
    exact ⟨add_nonneg ht.1 hs, (le_sub_iff_add_le.mp ht.2)⟩
  · intro t ht
    have d := h.2 (t + S) ⟨add_pos_of_pos_of_nonneg ht.1 hs, lt_sub_iff_add_lt.mp ht.2⟩
    simpa [Function.comp_def] using d.scomp t ((hasDerivAt_id' t).add_const S)

theorem lyapunov_of_bound (hV : ContDiff ℝ 1 V) {B : ℝ} (hB : 0 < B)
    (bound : ∀ (z : ℝ → Plane) (T : ℝ), 0 ≤ T → Segment V z T →
      length2 (z T) ≤ B * length2 (z 0)) : Lyapunov V := by
  intro ε hε
  refine ⟨ε/B, div_pos hε hB, ?_⟩
  intro p hp t ht
  refine (bound _ t ht.1 (trajectory_segment hV ht)).trans_lt ?_
  rw [trajectory_zero hV]
  exact (lt_div_iff₀' hB).mp hp

/-- A fixed negative rate away from each ball forces entry in finite time. -/
private theorem entry {r : ℝ → ℝ} {B C δ : ℝ} (hd : 0 < δ) (hc : C < 0)
    (h : ∀ T, 0 < T → (∀ t ∈ Icc 0 T, δ ≤ r t) → Real.log (r T) ≤ B + C * T) :
    ∃ t, 0 ≤ t ∧ r t < δ := by
  by_contra! hbad
  let a := B - Real.log δ
  let T := (|a| + 1) / (-C)
  have ht : 0 < T := div_pos (by positivity) (neg_pos.mpr hc)
  have hmul : -C * T = |a| + 1 := mul_div_cancel₀ _ (neg_ne_zero.mpr hc.ne)
  have hu := (Real.log_le_log hd (hbad T ht.le)).trans (h T ht (fun t ht' => hbad t ht'.1))
  have ha : B - Real.log δ ≤ |a| := le_abs_self _
  linarith

theorem attraction_of_rate (hV : ContDiff ℝ 1 V) (hs : Lyapunov V)
    (hf : ForwardComplete V) {M c : ℝ} {k : ℕ} (hc : c < 0)
    (rate : ∀ (z : ℝ → Plane) (T : ℝ), 0 < T → Segment V z T →
      ∀ δ : ℝ, 0 < δ → (∀ t ∈ Icc 0 T, δ ≤ length2 (z t)) →
        Real.log (length2 (z T)) ≤ Real.log (length2 (z 0)) + M + δ ^ k * c * T)
    (p : Plane) : Tendsto (trajectory V p) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hd, small⟩ := hs ε hε
  let z := trajectory V p
  have sol (T : ℝ) (h : 0 ≤ T) : Segment V z T := trajectory_segment hV (hf p T h)
  have neg := mul_neg_of_pos_of_neg (pow_pos hd k) hc
  obtain ⟨t, ht, hsmall⟩ := entry (r := fun s => length2 (z s))
    (B := Real.log (length2 (z 0)) + M) hd neg
    (fun T hT => rate z T hT (sol T hT.le) δ hd)
  filter_upwards [eventually_ge_atTop t] with T hT
  have seg := (sol T (ht.trans hT)).shift ht
  have hz : z (0 + t) = z t := by rw [zero_add]
  have le := sub_nonneg.mpr hT
  have h := small (z t) hsmall (T-t) (hf _ _ le)
  simp only [seg.eq_trajectory hV hz (right_mem_Icc.mpr le), sub_add_cancel] at h
  rw [dist_zero_right]
  exact (norm_le_length2 _).trans_lt h

end PlanarHgas
