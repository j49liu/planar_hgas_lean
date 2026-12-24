import PlanarHgas.QuasiReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-! The angle of the power map along one traversal of the weighted circle. -/

namespace PlanarHgas.Quasi
open Set Real

/-- A solution of the auxiliary tangent field on S, with first return
to (1,0) at T. No parametrization or speed of its image is assumed. -/
structure Turn (p q : ℕ) (u v : ℝ → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  start : u 0 = 1 ∧ v 0 = 0
  finish : u T = 1 ∧ v T = 0
  first : ∀ t ∈ Ioo 0 T, ¬(u t = 1 ∧ v t = 0)
  du : ∀ t, HasDerivAt u (-2 * p * v t ^ (2 * p - 1)) t
  dv : ∀ t, HasDerivAt v (2 * q * u t ^ (2 * q - 1)) t

noncomputable def speed (p q : ℕ) (u v : ℝ → ℝ) (t : ℝ) :=
  2 * p * q * u t ^ (q - 1) * v t ^ (p - 1)

noncomputable def angle (p q : ℕ) (u v : ℝ → ℝ) (t : ℝ) :=
  ∫ s in (0 : ℝ)..t, speed p q u v s

namespace Turn
variable {p q : ℕ} {u v : ℝ → ℝ} {T : ℝ} (h : Turn p q u v T)

include h

theorem speed_continuous : Continuous (speed p q u v) := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (h.du t).continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (h.dv t).continuousAt
  unfold speed
  fun_prop

theorem dangle (t : ℝ) : HasDerivAt (angle p q u v) (speed p q u v t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.speed_continuous.intervalIntegrable _ _)
    h.speed_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter h.speed_continuous.continuousAt

theorem angle_continuous : Continuous (angle p q u v) :=
  continuous_iff_continuousAt.mpr fun t => (h.dangle t).continuousAt

theorem coordinates (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    u t ^ q = cos (angle p q u v t) ∧ v t ^ p = sin (angle p q u v t) := by
  let X (s : ℝ) := u s ^ q
  let Y (s : ℝ) := v s ^ p
  let φ := angle p q u v
  let w := speed p q u v
  have dX (s : ℝ) : HasDerivAt X (-w s * Y s) s := by
    convert! (h.du s).fun_pow q using 1
    unfold Y w speed
    rw [show 2 * p - 1 = p - 1 + p by omega, pow_add]
    ring
  have dY (s : ℝ) : HasDerivAt Y (w s * X s) s := by
    convert! (h.dv s).fun_pow p using 1
    unfold X w speed
    rw [show 2 * q - 1 = q - 1 + q by omega, pow_add]
    ring
  -- The squared distance between the two parametrizations has zero derivative.
  let E (s : ℝ) := (X s - cos (φ s)) ^ 2 + (Y s - sin (φ s)) ^ 2
  have dE (s : ℝ) : HasDerivAt E 0 s := by
    convert! (((dX s).fun_sub (h.dangle s).cos).fun_pow 2).fun_add
      (((dY s).fun_sub (h.dangle s).sin).fun_pow 2) using 1
    simp only [w, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (dE s).differentiableAt)
    (fun s => (dE s).deriv) t 0
  have h0 : E 0 = 0 := by simp [E, X, Y, φ, angle, h.start.1, h.start.2, zero_pow hp.ne']
  rw [h0] at he
  unfold E at he
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero] at he
  exact he

theorem onS (hp : 0 < p) (hq : 0 < q) (t : ℝ) : OnS p q (u t) (v t) := by
  obtain ⟨hx, hy⟩ := h.coordinates hp hq t
  rw [onS_iff, hx, hy, cos_sq_add_sin_sq]

private theorem endpoint_cos (hp : 0 < p) (hq : 0 < q) : cos (angle p q u v T) = 1 := by
  rw [← (h.coordinates hp hq T).1, h.finish.1, one_pow]

/-- For odd weights injectivity prevents the lifted angle from reaching
2π before the first return or from staying at zero. -/
theorem angle_odd (hp : Odd p) (hq : Odd q) : angle p q u v T = 2 * π := by
  let φ := angle p q u v
  have hφ : φ 0 = 0 := by simp [φ, angle]
  have hm : Monotone φ := by
    apply monotone_of_hasDerivAt_nonneg h.dangle
    intro t
    exact mul_nonneg (mul_nonneg (by positivity)
      ((Nat.Odd.sub_odd hq odd_one).pow_nonneg (u t))) ((Nat.Odd.sub_odd hp odd_one).pow_nonneg (v t))
  have no_return (t : ℝ) (ht : t ∈ Ioo 0 T) (hc : cos (φ t) = 1) (hs : sin (φ t) = 0) : False := by
    obtain ⟨hx, hy⟩ := h.coordinates hp.pos hq.pos t
    refine h.first t ht ⟨hq.pow_injective ?_, hp.pow_injective ?_⟩
    · exact (hx.trans hc).trans (one_pow q).symm
    · exact (hy.trans hs).trans (zero_pow hp.pos.ne').symm
  have hnonneg : 0 ≤ φ T := hφ.symm.trans_le (hm h.pos.le)
  change φ T = 2 * π
  rcases lt_trichotomy (φ T) (2 * π) with hlt | he | hgt
  · have hzero : φ T = 0 := (cos_eq_one_iff_of_lt_of_lt
      (by linarith [pi_pos]) hlt).mp (h.endpoint_cos hp.pos hq.pos)
    have hmid : T / 2 ∈ Ioo 0 T := ⟨half_pos h.pos, half_lt_self h.pos⟩
    have hz := le_antisymm ((hm hmid.2.le).trans_eq hzero)
      (hφ.symm.trans_le (hm hmid.1.le))
    exact (no_return _ hmid (by rw [hz, cos_zero]) (by rw [hz, sin_zero])).elim
  · exact he
  · obtain ⟨t, ht, he⟩ := intermediate_value_Icc h.pos.le h.angle_continuous.continuousOn
      (show 2 * π ∈ Icc (φ 0) (φ T) from ⟨by rw [hφ]; positivity, hgt.le⟩)
    change φ t = 2 * π at he
    have ht0 : 0 < t := ht.1.lt_of_ne (fun h => by rw [← h, hφ] at he; linarith [pi_pos])
    have htT : t < T := ht.2.lt_of_ne (fun h => hgt.ne (h ▸ he.symm))
    exact (no_return _ ⟨ht0, htT⟩ (by rw [he, cos_two_pi]) (by rw [he, sin_two_pi])).elim

-- A path in either closed semicircle cannot wind around the origin.
theorem angle_even (hp : 0 < p) (hq : 0 < q) (he : Even p ∨ Even q) :
    angle p q u v T = 0 := by
  let φ := angle p q u v
  have hφ : φ 0 = 0 := by simp [φ, angle]
  obtain ⟨a, b, ha, hb, havoid⟩ : ∃ a b : ℝ, a ∈ Ioo (-(2 * π)) 0 ∧ b ∈ Ioo 0 (2 * π) ∧
      ∀ t : ℝ, φ t ≠ a ∧ φ t ≠ b := by
    rcases he with h₁ | h₂
    · refine ⟨-(π / 2), -(π / 2) + 2 * π, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, fun t => ?_⟩
      have hs : 0 ≤ sin (φ t) := (h₁.pow_nonneg (v t)).trans_eq (h.coordinates hp hq t).2
      constructor <;> intro hbad <;> norm_num [hbad] at hs
    · refine ⟨-π, π, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
        ⟨pi_pos, by linarith [pi_pos]⟩, fun t => ?_⟩
      have hs : 0 ≤ cos (φ t) := (h₂.pow_nonneg (u t)).trans_eq (h.coordinates hp hq t).1
      constructor <;> intro hbad <;> norm_num [hbad] at hs
  have hlo : a < φ T := by
    by_contra! hle
    obtain ⟨t, ht⟩ := intermediate_value_univ T 0 h.angle_continuous ⟨hle, ha.2.le.trans_eq hφ.symm⟩
    exact (havoid t).1 ht
  have hhi : φ T < b := by
    by_contra! hle
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 T h.angle_continuous ⟨hφ.trans_le hb.1.le, hle⟩
    exact (havoid t).2 ht
  exact (cos_eq_one_iff_of_lt_of_lt (ha.1.trans hlo) (hhi.trans hb.2)).mp (h.endpoint_cos hp hq)

end Turn
end PlanarHgas.Quasi
