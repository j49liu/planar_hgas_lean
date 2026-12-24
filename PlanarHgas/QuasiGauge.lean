import PlanarHgas.QuasiBase

/-! Transfer decay of the weighted radius to Euclidean stability,
forward completeness and attraction in physical time. -/

namespace PlanarHgas.Quasi
open Set Filter Topology Real

variable {p q δ : ℕ} {V : Plane → Plane}

theorem gauge_continuous (hp : 0 < p) (hq : 0 < q) : Continuous (gauge p q) := by
  have he : 0 < 1 / (2 * p * q : ℝ) := by positivity
  exact ((continuous_fst.pow _).add (continuous_snd.pow _)).rpow_const
    (fun _ => Or.inr he.le)

theorem gauge_zero (hp : 0 < p) (hq : 0 < q) : gauge p q 0 = 0 := by
  simp only [gauge, Prod.fst_zero, Prod.snd_zero, zero_pow (by omega : 2*q ≠ 0),
    zero_pow (by omega : 2*p ≠ 0), zero_add]
  exact Real.zero_rpow (by positivity)

theorem gauge_pos (hp : 0 < p) (hq : 0 < q) {z : Plane} (hz : z ≠ 0) :
    0 < gauge p q z := by
  apply Real.rpow_pos_of_pos
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun h => hz (Prod.ext hx h)
    rw [hx, zero_pow (by omega : 2*q ≠ 0), zero_add]
    exact lt_of_le_of_ne ((even_two_mul p).pow_nonneg _) (pow_ne_zero _ hy).symm
  · have ht := lt_of_le_of_ne ((even_two_mul q).pow_nonneg z.1) (pow_ne_zero _ hx).symm
    by_cases hy : z.2 = 0
    · rwa [hy, zero_pow (by omega : 2*p ≠ 0), add_zero]
    · exact add_pos ht (lt_of_le_of_ne ((even_two_mul p).pow_nonneg _) (pow_ne_zero _ hy).symm)

private theorem gauge_nonneg (p q : ℕ) (z : Plane) : 0 ≤ gauge p q z :=
  Real.rpow_nonneg (add_nonneg ((even_two_mul q).pow_nonneg _)
    ((even_two_mul p).pow_nonneg _)) _

/-- Each coordinate is bounded by the corresponding power of the radius. -/
theorem gauge_coordinates (hp : 0 < p) (hq : 0 < q) (z : Plane) :
    |z.1| ≤ gauge p q z ^ p ∧ |z.2| ≤ gauge p q z ^ q := by
  have hg : gauge p q z ^ (2*p*q) = z.1^(2*q) + z.2^(2*p) := by
    have hn : 2*p*q ≠ 0 := by positivity
    unfold gauge
    rw [one_div, ← show ((2*p*q : ℕ) : ℝ) = 2*p*q by push_cast; rfl]
    exact Real.rpow_inv_natCast_pow (add_nonneg ((even_two_mul q).pow_nonneg _)
      ((even_two_mul p).pow_nonneg _)) hn
  have h := gauge_nonneg p q z
  constructor
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg h p) (by omega : 2*q ≠ 0)).mp
    rw [(even_two_mul q).pow_abs, ← pow_mul, show p * (2*q) = 2*p*q by ring, hg]
    exact le_add_of_nonneg_right ((even_two_mul p).pow_nonneg _)
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg h q) (by omega : 2*p ≠ 0)).mp
    rw [(even_two_mul p).pow_abs, ← pow_mul, show q * (2*p) = 2*p*q by ring, hg]
    exact le_add_of_nonneg_left ((even_two_mul q).pow_nonneg _)

private theorem norm_bound (hp : 0 < p) (hq : 0 < q) {z : Plane} {R : ℝ}
    (h : gauge p q z ≤ R) : ‖z‖ ≤ max (R^p) (R^q) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hc := gauge_coordinates hp hq z
  have hpow (n : ℕ) := pow_le_pow_left₀ (gauge_nonneg p q z) h n
  exact max_le_max (hc.1.trans (hpow p)) (hc.2.trans (hpow q))

private theorem small_length (hp : 0 < p) (hq : 0 < q) {z : Plane} {ε : ℝ}
    (h : gauge p q z < min (ε / 2) 1) : length2 z < ε := by
  obtain ⟨he, h1⟩ := lt_min_iff.mp h
  have hle (n : ℕ) (hn : 0 < n) : gauge p q z ^ n ≤ gauge p q z :=
    pow_le_of_le_one (gauge_nonneg p q z) h1.le hn.ne'
  have hz := (norm_bound hp hq (le_refl (gauge p q z))).trans (max_le (hle p hp) (hle q hq))
  exact (length2_le z).trans_lt ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp (hz.trans_lt he))

-- Remaining outside a sublevel set would force the logarithmic radius
-- below the logarithm of its positive lower bound.
private theorem gauge_entry {r : ℝ → ℝ} {b C L : ℝ} (hb : 0 < b) (hc : C < 0)
    (h : ∀ T, 0 < T → (∀ t ∈ Icc 0 T, b ≤ r t) → log (r T) ≤ L + C * T) :
    ∃ t, 0 ≤ t ∧ r t < b := by
  by_contra! hn
  let T := (|L - log b| + 1) / (-C)
  have ht : 0 < T := div_pos (by positivity) (neg_pos.mpr hc)
  have he : -C * T = |L - log b| + 1 := mul_div_cancel₀ _ (neg_ne_zero.mpr hc.ne)
  have hlog := (log_le_log hb (hn T ht.le)).trans (h T ht (fun t hu => hn t hu.1))
  linarith [le_abs_self (L - log b)]

/-- Uniform control of the weighted radius gives stability and forward
completeness. The negative rate on each exterior region forces attraction. -/
theorem gas_of_decay (hp : 0 < p) (hq : 0 < q) (hV : ContDiff ℝ 1 V)
    (h0 : V 0 = 0) (h : GaugeDecay p q δ V) : GAS V := by
  obtain ⟨M,c,hc,est⟩ := h
  let B := max (exp M) 1
  have hB : 0 < B := lt_max_of_lt_left (exp_pos M)
  have bound (z : ℝ → Plane) (T : ℝ) (ht : 0 ≤ T) (sol : Segment V z T) :
      gauge p q (z T) ≤ B * gauge p q (z 0) := by
    by_cases hz : z 0 = 0
    · have hzt : z T = 0 :=
        sol.unique (Segment.const h0 T) hV (Or.inl hz) (right_mem_Icc.mpr ht)
      rw [hzt, hz, gauge_zero hp hq, mul_zero]
    have hn := (gauge_pos hp hq hz).le
    rcases ht.eq_or_lt with rfl | ht'
    · exact le_mul_of_one_le_left hn (le_max_right _ _)
    have pos (t : ℝ) (hs : t ∈ Icc 0 T) := gauge_pos hp hq (sol.ne_zero hV h0 hz hs)
    exact (est z T ht' sol pos).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  have hf : ForwardComplete V := by
    intro x
    let R := B * gauge p q x
    refine lifetime_of_bounded hV (B := max (R^p) (R^q)) ?_
    intro t ht
    have hb := bound _ t ht.1 (trajectory_segment hV ht)
    rw [trajectory_zero hV] at hb
    exact norm_bound hp hq hb
  have hs : Lyapunov V := by
    intro ε hε
    let b := min (ε / 2) 1 / B
    have hb : 0 < b := div_pos (lt_min (half_pos hε) one_pos) hB
    obtain ⟨d,hd,hsmall⟩ := Metric.continuous_iff.mp (gauge_continuous hp hq) 0 b hb
    refine ⟨d,hd,?_⟩
    intro x hx t ht
    have hsx := hsmall x (by rw [dist_zero_right]; exact (norm_le_length2 x).trans_lt hx)
    rw [gauge_zero hp hq, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg p q x)] at hsx
    have hu := bound _ t ht.1 (trajectory_segment hV ht)
    rw [trajectory_zero hV] at hu
    exact small_length hp hq (hu.trans_lt ((lt_div_iff₀' hB).mp hsx))
  refine ⟨hs, hf, ?_⟩
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := min (ε / 2) 1 / B
  have hb : 0 < b := div_pos (lt_min (half_pos hε) one_pos) hB
  let z := trajectory V x
  have sol (T : ℝ) (ht : 0 ≤ T) : Segment V z T := trajectory_segment hV (hf x T ht)
  have neg := mul_neg_of_pos_of_neg (pow_pos hb δ) hc
  obtain ⟨t,ht,hsmall⟩ := gauge_entry (r := fun s => gauge p q (z s))
    (L := log (gauge p q (z 0)) + M) hb neg
    (fun T hT hu => (est z T hT (sol T hT.le)
      (fun s hs' => hb.trans_le (hu s hs'))).2 b hb hu)
  filter_upwards [eventually_ge_atTop t] with T hT
  have htail := bound _ _ (sub_nonneg.mpr hT) ((sol T (ht.trans hT)).shift ht)
  simp only [sub_add_cancel, zero_add] at htail
  rw [dist_zero_right]
  exact (norm_le_length2 _).trans_lt
    (small_length hp hq (htail.trans_lt ((lt_div_iff₀' hB).mp hsmall)))

end PlanarHgas.Quasi
