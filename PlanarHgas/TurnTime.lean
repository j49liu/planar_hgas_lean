import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! A uniform time bound for a full turn outside a disk about the origin. -/

namespace PlanarHgas

open Set

/-- A continuous nonvanishing periodic angular rate stays away from zero. -/
theorem angular_lower_bound {Ω : ℝ → ℝ} (hΩ : Continuous Ω)
    (pΩ : Function.Periodic Ω (2 * Real.pi)) (hne : ∀ θ, Ω θ ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ θ, m ≤ |Ω θ| := by
  have hc := pΩ.compact_of_continuous Real.two_pi_pos.ne' hΩ
  obtain ⟨_, ⟨x, rfl⟩, hmin⟩ :=
    hc.exists_isMinOn (range_nonempty Ω) continuous_abs.continuousOn
  exact ⟨|Ω x|, abs_pos.mpr (hne x), fun θ => hmin (mem_range_self θ)⟩

/-- A lift with radius at least ε completes a full turn in the direction of Ω
before any time strictly larger than 2π / (ε^k m). -/
theorem turn_before {Ω θ r : ℝ → ℝ} {ε m T : ℝ} {k : ℕ}
    (hΩ : Continuous Ω) (hm : 0 < m) (hb : ∀ x, m ≤ |Ω x|)
    (hε : 0 < ε) (hT : 2 * Real.pi / (ε ^ k * m) < T)
    (hr : ∀ t ∈ Ioo 0 T, ε ≤ r t) (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * Ω (θ t)) t) :
    ∃ t ∈ Ioo 0 T, (0 < Ω 0 ∧ θ t = θ 0 + 2 * Real.pi) ∨
      (Ω 0 < 0 ∧ θ t = θ 0 - 2 * Real.pi) := by
  have hspeed := mul_pos (pow_pos hε k) hm
  have ht := (div_pos Real.two_pi_pos hspeed).trans hT
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope θ _ ht hθ hd
  rw [sub_zero, eq_div_iff ht.ne'] at heq
  have htravel : 2 * Real.pi < r s ^ k * |Ω (θ s)| * T := by
    rw [div_lt_iff₀ hspeed, mul_comm T] at hT
    exact hT.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hε.le (hr s hs) k) (hb (θ s)) hm.le
        (pow_nonneg (hε.le.trans (hr s hs)) k)) ht.le)
  have hne (x : ℝ) := abs_pos.mp (hm.trans_le (hb x))
  rcases lt_or_gt_of_ne (hne (θ s)) with hneg | hpos
  · have h0 : Ω 0 < 0 := by
      by_contra! h
      obtain ⟨x, hx⟩ := intermediate_value_univ (θ s) 0 hΩ ⟨hneg.le, h⟩
      exact hne x hx
    rw [abs_of_neg hneg, mul_neg, neg_mul, heq] at htravel
    have hmem : θ 0 - 2 * Real.pi ∈ Ioo (θ T) (θ 0) :=
      ⟨by linarith only [htravel], sub_lt_self _ Real.two_pi_pos⟩
    obtain ⟨t, h, he⟩ := intermediate_value_Ioo' ht.le hθ hmem
    exact ⟨t, h, Or.inr ⟨h0, he⟩⟩
  · have h0 : 0 < Ω 0 := by
      by_contra! h
      obtain ⟨x, hx⟩ := intermediate_value_univ 0 (θ s) hΩ ⟨h, hpos.le⟩
      exact hne x hx
    rw [abs_of_pos hpos, heq] at htravel
    have hmem : θ 0 + 2 * Real.pi ∈ Ioo (θ 0) (θ T) :=
      ⟨lt_add_of_pos_right _ Real.two_pi_pos, by linarith only [htravel]⟩
    obtain ⟨t, h, he⟩ := intermediate_value_Ioo ht.le hθ hmem
    exact ⟨t, h, Or.inl ⟨h0, he⟩⟩

/-- The time bound depends only on the angular rate, degree and minimum radius. -/
theorem turn_time {Ω : ℝ → ℝ} {ε : ℝ} (k : ℕ) (hΩ : Continuous Ω)
    (pΩ : Function.Periodic Ω (2 * Real.pi)) (hne : ∀ θ, Ω θ ≠ 0) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ θ r : ℝ → ℝ, (∀ t ∈ Ioo 0 T, ε ≤ r t) →
      ContinuousOn θ (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt θ (r t ^ k * Ω (θ t)) t) →
      ∃ t ∈ Ioo 0 T, θ t = θ 0 + 2 * Real.pi ∨ θ t = θ 0 - 2 * Real.pi := by
  obtain ⟨m, hm, hb⟩ := angular_lower_bound hΩ pΩ hne
  obtain ⟨T, hT⟩ := exists_gt (2 * Real.pi / (ε ^ k * m))
  refine ⟨T, (div_pos Real.two_pi_pos (mul_pos (pow_pos hε k) hm)).trans hT, ?_⟩
  intro θ r hr hθ hd
  obtain ⟨t, ht, he⟩ := turn_before hΩ hm hb hε hT hr hθ hd
  exact ⟨t, ht, he.imp And.right And.right⟩

end PlanarHgas
