import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas

open Set
open scoped NNReal

namespace PlanarHgas

/-- On every ray, subtracting one fixed multiple of Ω² makes R uniformly negative. -/
private theorem uniform_ray_bound {L : ℝ} (hL : 0 < L) {R Ω : ℝ → ℝ} (hR : Continuous R) (hΩ : Continuous Ω)
    (pR : Function.Periodic R L) (pΩ : Function.Periodic Ω L)
    (hneg : ∀ θ, Ω θ = 0 → R θ < 0) :
    ∃ K c : ℝ, c < 0 ∧ ∀ θ, R θ - Ω θ * (K * Ω θ) ≤ c := by
  let g : ℝ → ℝ × ℝ := fun θ => (R θ, Ω θ)
  have pg : Function.Periodic g L := by
    intro x
    simp [g, pR x, pΩ x]
  have hc := pg.compact_of_continuous hL.ne' (hR.prodMk hΩ)
  let value : ℝ → ℝ × ℝ → ℝ := fun K z => z.1 - K * z.2 ^ 2
  let U : ℝ → Set (ℝ × ℝ) := fun K => {z | value K z < 0}
  have hval (K : ℝ) : Continuous (value K) :=
    continuous_fst.sub (continuous_const.mul (continuous_snd.pow 2))
  have hmono : Monotone U := by
    intro A B hAB z hz
    exact lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_right hAB (sq_nonneg z.2)) _) hz
  have cover : range g ⊆ ⋃ K, U K := by
    rintro _ ⟨θ, rfl⟩
    apply mem_iUnion.mpr
    by_cases hz : Ω θ = 0
    · exact ⟨0, by simpa [U, value, g] using hneg θ hz⟩
    · obtain ⟨K, hK⟩ := exists_gt (R θ / Ω θ ^ 2)
      exact ⟨K, sub_neg.mpr ((div_lt_iff₀ (sq_pos_of_ne_zero hz)).mp hK)⟩
  obtain ⟨K, hK⟩ := hc.elim_directed_cover U
    (fun K => isOpen_lt (hval K) continuous_const) cover hmono.directed_le
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn (range_nonempty g) (hval K).continuousOn
  refine ⟨K, value K z, hK hz, fun θ => ?_⟩
  rw [show Ω θ * (K * Ω θ) = K * Ω θ ^ 2 by ring]
  exact hmax (mem_range_self (f := g) θ)

/-- A zero of Ω attained at an interior time forces the angle to be constant. -/
theorem angle_constant_at_zero {Ω a θ : ℝ → ℝ} {T t₀ : ℝ}
    (hΩ : ContDiff ℝ 1 Ω) (ha : ContinuousOn a (Icc 0 T)) (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * Ω (θ t)) t)
    (ht₀ : t₀ ∈ Ioo 0 T) (hz : Ω (θ t₀) = 0) :
    EqOn θ (fun _ => θ t₀) (Icc 0 T) := by
  let s := θ '' Icc 0 T
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hθ) hΩ.locallyLipschitz.locallyLipschitzOn
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hmem (t : ℝ) (ht : t ∈ Ioo 0 T) : θ t ∈ s :=
    mem_image_of_mem θ (Ioo_subset_Icc_self ht)
  have hv (t : ℝ) (ht : t ∈ Ioo 0 T) :
      LipschitzOnWith (A.toNNReal * L) (fun x => a t * Ω x) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hAt : ‖a t‖ ≤ (A.toNNReal : ℝ) :=
      (hA t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal A)
    rw [dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul hAt (by simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy)
      (norm_nonneg _) (by positivity)
  refine ODE_solution_unique_of_mem_Icc (v := fun t x => a t * Ω x) (s := fun _ => s)
    hv ht₀ hθ hd hmem continuousOn_const ?_ (fun _ _ => hmem _ ht₀) rfl
  intro t _
  simpa [hz] using hasDerivAt_const t (θ t₀)

/-- A trajectory cannot pass a periodic copy of a zero of Ω. No sign condition on a is needed. -/
theorem angular_confinement_period {L : ℝ} (hL : 0 < L) {Ω a θ : ℝ → ℝ} {T : ℝ}
    (hΩ : ContDiff ℝ 1 Ω) (pΩ : Function.Periodic Ω L) (hz : ∃ θ, Ω θ = 0)
    (hT : 0 < T) (ha : ContinuousOn a (Icc 0 T)) (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * Ω (θ t)) t) :
    |θ T - θ 0| ≤ L := by
  have crosses (x y : ℝ) (h : L < y - x) (hi : Ioo x y ⊆ θ '' Ioo 0 T) :
      θ 0 = θ T := by
    obtain ⟨u, hu, hu'⟩ := exists_between (show x < y - L by linarith)
    have hz' : 0 ∈ Ω '' Icc u (u + L) := by
      rw [← uIcc_of_le (le_add_of_nonneg_right hL.le),
        pΩ.image_uIcc hL.ne']
      exact hz
    obtain ⟨z, ⟨huz, hzy⟩, hzΩ⟩ := hz'
    obtain ⟨t, ht, htz⟩ := hi (show z ∈ Ioo x y from ⟨hu.trans_le huz, by linarith⟩)
    have hconst := angle_constant_at_zero hΩ ha hθ hd ht (htz.symm ▸ hzΩ)
    exact (hconst (left_mem_Icc.mpr hT.le)).trans (hconst (right_mem_Icc.mpr hT.le)).symm
  apply abs_sub_le_iff.mpr
  constructor
  · by_contra! h
    have := crosses _ _ h (intermediate_value_Ioo hT.le hθ)
    linarith [hL]
  · by_contra! h
    have := crosses _ _ h (intermediate_value_Ioo' hT.le hθ)
    linarith [hL]

/-- When an invariant ray exists, a primitive of KΩ changes by a bounded amount
between trajectory endpoints and R − KΩ² has a strictly negative upper bound. -/
theorem ray_potential_period {L : ℝ} (hL : 0 < L) {R Ω : ℝ → ℝ} (hR : Continuous R) (hΩ : ContDiff ℝ 1 Ω)
    (pR : Function.Periodic R L) (pΩ : Function.Periodic Ω L)
    (hz : ∃ θ, Ω θ = 0) (hneg : ∀ θ, Ω θ = 0 → R θ < 0) :
    ∃ (F f : ℝ → ℝ) (M c : ℝ), (∀ θ, HasDerivAt F (f θ) θ) ∧ c < 0 ∧
      (∀ θ, R θ - Ω θ * f θ ≤ c) ∧
      ∀ (a θ : ℝ → ℝ) (T : ℝ), 0 < T → ContinuousOn a (Icc 0 T) →
        ContinuousOn θ (Icc 0 T) → (∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * Ω (θ t)) t) →
        |F (θ T) - F (θ 0)| ≤ M := by
  obtain ⟨K, c, hc, hbound⟩ := uniform_ray_bound hL hR hΩ.continuous pR pΩ hneg
  let f := fun x => K * Ω x
  let F := fun x => ∫ u in (0 : ℝ)..x, f u
  have hf : Continuous f := continuous_const.mul hΩ.continuous
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have pf : Function.Periodic f L := fun x => congrArg (K * ·) (pΩ x)
  have hcompact := pf.compact_of_continuous hL.ne' hf
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn continuousOn_id
  have hnorm (x : ℝ) : ‖f x‖ ≤ C := hC _ (mem_range_self x)
  refine ⟨F, f, C * L, c, hF, hc, hbound, ?_⟩
  intro a θ T hT ha hθ hd
  have htravel := angular_confinement_period hL hΩ pΩ hz hT ha hθ hd
  have hmv : ‖F (θ T) - F (θ 0)‖ ≤ C * ‖θ T - θ 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hF x).hasDerivWithinAt) (fun x _ => hnorm x) (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left htravel ((norm_nonneg _).trans (hnorm 0)))

theorem angular_confinement {Ω a θ : ℝ → ℝ} {T : ℝ}
    (hΩ : ContDiff ℝ 1 Ω) (pΩ : Function.Periodic Ω (2 * Real.pi)) (hz : ∃ θ, Ω θ = 0)
    (hT : 0 < T) (ha : ContinuousOn a (Icc 0 T)) (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * Ω (θ t)) t) :
    |θ T - θ 0| ≤ 2 * Real.pi :=
  angular_confinement_period Real.two_pi_pos hΩ pΩ hz hT ha hθ hd

theorem ray_potential {R Ω : ℝ → ℝ} (hR : Continuous R) (hΩ : ContDiff ℝ 1 Ω)
    (pR : Function.Periodic R (2 * Real.pi)) (pΩ : Function.Periodic Ω (2 * Real.pi))
    (hz : ∃ θ, Ω θ = 0) (hneg : ∀ θ, Ω θ = 0 → R θ < 0) :
    ∃ (F f : ℝ → ℝ) (M c : ℝ), (∀ θ, HasDerivAt F (f θ) θ) ∧ c < 0 ∧
      (∀ θ, R θ - Ω θ * f θ ≤ c) ∧
      ∀ (a θ : ℝ → ℝ) (T : ℝ), 0 < T → ContinuousOn a (Icc 0 T) →
        ContinuousOn θ (Icc 0 T) → (∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * Ω (θ t)) t) →
        |F (θ T) - F (θ 0)| ≤ M :=
  ray_potential_period Real.two_pi_pos hR hΩ pR pΩ hz hneg

end PlanarHgas
