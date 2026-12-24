import PlanarHgas.Attraction
import PlanarHgas.Continuation
import PlanarHgas.Estimates
import PlanarHgas.Dense
import PlanarHgas.Necessity

/-! Theorem 3.1 in physical time, using a correction to the logarithmic radius. -/
namespace PlanarHgas
open Set

variable {P Q : Component} {k : ℕ}

theorem gas_of_polar_test
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))
    (good : ((∃ θ, angular P Q θ = 0) ∧ ∀ θ, angular P Q θ = 0 → radial P Q θ < 0) ∨
      ((∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q < 0)) :
    GAS (field P Q) := by
  have hv : ContDiff ℝ 1 (field P Q) := hp.prodMk hq
  have h0 : field P Q 0 = 0 :=
    Prod.ext (by simpa using hP 0 0 0) (by simpa using hQ 0 0 0)
  obtain ⟨M,c,hc,est⟩ := polar_decay hP hQ hp hq good
  let B := max (Real.exp M) 1
  have hB : 0 < B := lt_max_of_lt_left (Real.exp_pos M)
  have bound (z : ℝ → Plane) (T : ℝ) (ht : 0 ≤ T) (sol : Segment (field P Q) z T) :
      length2 (z T) ≤ B * length2 (z 0) := by
    by_cases hz : z 0 = 0
    · have hzt : z T = 0 := sol.unique (Segment.const h0 T) hv (Or.inl hz) (right_mem_Icc.mpr ht)
      simp [hzt, hz]
    have hn := length2_pos hz
    rcases ht.eq_or_lt with rfl | ht'
    · exact le_mul_of_one_le_left hn.le (le_max_right _ _)
    have pos (t : ℝ) (hs : t ∈ Icc 0 T) := length2_pos (sol.ne_zero hv h0 hz hs)
    exact (est _ _ _ ht' sol.solves pos).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le)
  have hs := lyapunov_of_bound hv hB bound
  have hf : ForwardComplete (field P Q) := by
    intro p
    apply lifetime_of_bounded hv (B := B * length2 p)
    intro t ht
    have h := bound _ t ht.1 (trajectory_segment hv ht)
    rw [trajectory_zero hv] at h
    exact (norm_le_length2 _).trans h
  refine ⟨hs, hf, attraction_of_rate (M := M) (k := k) hv hs hf hc ?_⟩
  intro z T ht sol δ hd hδ
  exact (est _ _ _ ht sol.solves (fun t hs => hd.trans_le (hδ t hs))).2 δ hd hδ

/-- Angular criterion for all continuously differentiable planar fields
homogeneous of degree k+1 under real scalars. -/
theorem gas_iff_polar_test
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2)) :
    GAS (field P Q) ↔
      ((∃ θ, angular P Q θ = 0) ∧ ∀ θ, angular P Q θ = 0 → radial P Q θ < 0) ∨
      ((∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q < 0) := by
  refine ⟨fun h => ?_, gas_of_polar_test hP hQ hp hq⟩
  by_cases hz : ∃ θ, angular P Q θ = 0
  · exact Or.inl ⟨hz, gas_radial_neg hP hQ hp hq h⟩
  push Not at hz
  exact Or.inr ⟨hz, gas_turn_neg hP hQ hp hq h hz⟩

/-- Theorem 3.1, with no smoothness or homogeneity hypotheses left for
the caller. The two inputs are the dense coefficient lists in Section 2. -/
theorem dense_gas_iff {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ) :
    let P := dense d a
    let Q := dense d b
    GAS (field P Q) ↔
      ((∃ θ, angular P Q θ = 0) ∧ ∀ θ, angular P Q θ = 0 → radial P Q θ < 0) ∨
      ((∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q < 0) := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ k =>
    exact gas_iff_polar_test (dense_homogeneous _ a) (dense_homogeneous _ b)
      (dense_smooth _ a) (dense_smooth _ b)

end PlanarHgas
