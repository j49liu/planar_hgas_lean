import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Local comparison of two real analytic functions in the invariant-ray case. -/

namespace PlanarHgas

open Filter Topology

/-- After removing the common power of x−a, the quotient is continuous near a. -/
private theorem power_comparison {u v : ℝ → ℝ} {a : ℝ} {m n : ℕ}
    (hu : ContinuousAt u a) (hv : ContinuousAt v a) (hne : v a ≠ 0) (hm : n ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 a, |(x - a) ^ m * u x| ≤ C * |(x - a) ^ n * v x| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  let q := fun x => (x - a) ^ k * u x / v x
  have hq : ContinuousAt q a :=
    (((continuousAt_id.sub continuousAt_const).pow k).mul hu).div hv hne
  refine ⟨|q a| + 1, add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one, ?_⟩
  have hbound : ∀ᶠ x in 𝓝 a, |q x| < |q a| + 1 :=
    hq.abs.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hbound, hv.eventually_ne hne] with x hx hvx
  have heq : (x - a) ^ (n + k) * u x = q x * ((x - a) ^ n * v x) := by
    rw [pow_add, mul_assoc, mul_left_comm (q x)]
    unfold q
    rw [div_mul_cancel₀ _ hvx]
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)

/-- Either R is locally bounded by a multiple of Ω in magnitude, or Ω
vanishes to at least one higher order than R. Both estimates include a itself. -/
theorem analytic_ratio {R Ω : ℝ → ℝ} {a : ℝ}
    (hR : AnalyticAt ℝ R a) (hΩ : AnalyticAt ℝ Ω a) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 a, |R x| ≤ C * |Ω x|) ∨
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 a, |Ω x| ≤ C * |x - a| * |R x|) := by
  by_cases hz : ∀ᶠ x in 𝓝 a, R x = 0
  · refine Or.inl ⟨0, le_rfl, ?_⟩
    filter_upwards [hz] with x hx
    simp [hx]
  by_cases hz' : ∀ᶠ x in 𝓝 a, Ω x = 0
  · refine Or.inr ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hz'] with x hx
    rw [hx, abs_zero, one_mul]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨m, u, hu, hu0, hRu⟩ := hR.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  obtain ⟨n, v, hv, hv0, hΩv⟩ := hΩ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz'
  rcases le_or_gt n m with h | h
  · obtain ⟨C, hC, hbound⟩ := power_comparison hu.continuousAt hv.continuousAt hv0 h
    refine Or.inl ⟨C, hC.le, ?_⟩
    filter_upwards [hRu, hΩv, hbound] with x hx hy hb
    rw [hx, hy, smul_eq_mul, smul_eq_mul]
    exact hb
  · obtain ⟨C, hC, hbound⟩ :=
      power_comparison hv.continuousAt hu.continuousAt hu0 (Nat.succ_le_of_lt h)
    refine Or.inr ⟨C, hC, ?_⟩
    filter_upwards [hRu, hΩv, hbound] with x hx hy hb
    rw [hx, hy, smul_eq_mul, smul_eq_mul, mul_assoc C, ← abs_mul,
      mul_left_comm (x - a), ← mul_assoc, ← pow_succ]
    exact hb

end PlanarHgas
