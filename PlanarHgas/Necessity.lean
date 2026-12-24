import PlanarHgas.Trajectory
import PlanarHgas.Estimates
import PlanarHgas.Ray

/-! Necessity of the two inequalities in the planar homogeneous GAS criterion. -/

namespace PlanarHgas
open Set Filter Topology

/-- Global attraction excludes any equilibrium other than the origin. -/
theorem not_gas_of_equilibrium {V : Plane → Plane} (hv : ContDiff ℝ 1 V)
    {p : Plane} (hp : p ≠ 0) (he : V p = 0) : ¬ GAS V := by
  intro h
  have heq : trajectory V p =ᶠ[atTop] (fun _ => p) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (Segment.const he t).eq_trajectory hv rfl (right_mem_Icc.mpr ht)
  exact hp (tendsto_nhds_unique tendsto_const_nhds ((h.2.2 p).congr' heq))

variable {P Q : ℝ → ℝ → ℝ} {k : ℕ}

/-- At an angular equilibrium the velocity is radial. A zero radial rate
gives a nonzero equilibrium and a positive one gives an expanding ray. -/
theorem gas_radial_neg
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : ℝ × ℝ => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : ℝ × ℝ => Q z.1 z.2))
    (h : GAS (field P Q)) : ∀ θ, angular P Q θ = 0 → radial P Q θ < 0 := by
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  intro θ hθ
  let a := Real.cos θ
  let b := Real.sin θ
  have hunit : a ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hne : (a, b) ≠ (0 : Plane) := by
    intro he
    have ha : a = 0 := congrArg Prod.fst he
    have hb : b = 0 := congrArg Prod.snd he
    simp [ha, hb] at hunit
  change a * Q a b - b * P a b = 0 at hθ
  have h₁ : P a b = radial P Q θ * a := by
    change P a b = (a * P a b + b * Q a b) * a
    linear_combination -(P a b) * hunit - b * hθ
  have h₂ : Q a b = radial P Q θ * b := by
    change Q a b = (a * P a b + b * Q a b) * b
    linear_combination -(Q a b) * hunit + a * hθ
  by_contra! hnonneg
  rcases hnonneg.eq_or_lt with hz | hpos
  · have he : field P Q (a, b) = 0 := by
      apply Prod.ext
      · exact h₁.trans (by rw [← hz, zero_mul]; rfl)
      · exact h₂.trans (by rw [← hz, zero_mul]; rfl)
    exact not_gas_of_equilibrium hv hne he h
  · have hn : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! he
      exact hne (Prod.ext he.1 he.2)
    refine not_stable_of_ray (P := P) (Q := Q) k hpos hn ?_ ?_
      ((stable_iff_lyapunov hv).mpr h.1)
    · intro s _
      rw [hP, h₁]
      ring
    · intro s _
      rw [hQ, h₂]
      ring

/-- A nonnegative turn integral prevents the trajectory from (1,0)
from approaching the origin. -/
theorem gas_turn_neg
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : ℝ × ℝ => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : ℝ × ℝ => Q z.1 z.2))
    (h : GAS (field P Q)) (hne : ∀ θ, angular P Q θ ≠ 0) : turnIntegral P Q < 0 := by
  by_contra! hi
  obtain ⟨M, hbound⟩ := polar_growth hP hQ hp hq hne hi
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  have hv0 : field P Q 0 = 0 := by
    have hp0 : P 0 0 = 0 := by simpa using hP 0 0 0
    have hq0 : Q 0 0 = 0 := by simpa using hQ 0 0 0
    exact Prod.ext hp0 hq0
  let p : Plane := (1, 0)
  have hn : p ≠ 0 := fun e => one_ne_zero (congrArg Prod.fst e)
  let z := trajectory (field P Q) p
  have h0 : z 0 = p := trajectory_zero hv p
  have hpos := mul_pos (Real.exp_pos (-M)) (length2_pos hn)
  have hlim : Tendsto (fun t => length2 (z t)) atTop (𝓝 0) := by
    have hc : Continuous length2 := continuous_radius
    simpa only [length2_zero, Function.comp_def] using (hc.tendsto 0).comp (h.2.2 p)
  obtain ⟨T, ht, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds hpos))).exists
  have sol : Segment (field P Q) z T := trajectory_segment hv (h.2.1 p T ht.le)
  have hn0 : z 0 ≠ 0 := h0.symm ▸ hn
  have hlower : Real.exp (-M) * length2 (z 0) ≤ length2 (z T) :=
    hbound _ _ T ht sol.solves (fun _ ht' => length2_pos (sol.ne_zero hv hv0 hn0 ht'))
  rw [h0] at hlower
  exact (not_lt_of_ge hlower) hsmall

end PlanarHgas
