import PlanarHgas.RayNecessity
import PlanarHgas.RayStability
import PlanarHgas.RotatingStability
import PlanarHgas.Dense

/-! The Lyapunov criterion in Section 9, including non-isolated equilibria. -/

namespace PlanarHgas
open Real

def circleBound (P Q : Component) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, x^2 + y^2 = 1 →
    x * P x y + y * Q x y ≤ C * |x * Q x y - y * P x y|

theorem circleBound_iff (P Q : Component) : circleBound P Q ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, radial P Q θ ≤ C * |angular P Q θ| := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun θ => h _ _ (cos_sq_add_sin_sq θ)⟩
  rintro ⟨C, hC, h⟩
  refine ⟨C, hC, ?_⟩
  intro x y hxy
  let z : ℂ := ⟨x, y⟩
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hxy, sqrt_one]
  have hx : cos z.arg = x := by simpa only [hn, one_mul] using Complex.norm_mul_cos_arg z
  have hy : sin z.arg = y := by simpa only [hn, one_mul] using Complex.norm_mul_sin_arg z
  simpa only [radial, angular, hx, hy] using h z.arg

theorem dense_analytic (d : ℕ) (a : Fin (d+1) → ℝ) (θ : ℝ) :
    AnalyticAt ℝ (fun t => dense d a (cos t) (sin t)) θ := by
  unfold dense
  fun_prop

/-- For dense polynomial fields with invariant rays, Lyapunov stability
is equivalent to a single bound on the whole unit circle. -/
theorem dense_ray_lyapunov_iff {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ)
    (hz : ∃ θ, angular (dense d a) (dense d b) θ = 0) :
    Lyapunov (field (dense d a) (dense d b)) ↔ circleBound (dense d a) (dense d b) := by
  rw [circleBound_iff]
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ k =>
    have hP := dense_homogeneous _ a
    have hQ := dense_homogeneous _ b
    have hp := dense_smooth _ a
    have hq := dense_smooth _ b
    refine ⟨ray_bound_of_lyapunov hP hQ hp hq ?_ ?_, lyapunov_of_ray_bound hP hQ hp hq hz⟩
    · exact fun θ => (analyticAt_cos.mul (dense_analytic _ a θ)).add
        (analyticAt_sin.mul (dense_analytic _ b θ))
    · exact fun θ => (analyticAt_cos.mul (dense_analytic _ b θ)).sub
        (analyticAt_sin.mul (dense_analytic _ a θ))

/-- The full two-branch test used in Theorem 9.3, for any positive degree. -/
theorem dense_lyapunov_iff {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ) :
    let P := dense d a
    let Q := dense d b
    Lyapunov (field P Q) ↔
      ((∃ θ, angular P Q θ = 0) ∧ circleBound P Q) ∨
      ((∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q ≤ 0) := by
  intro P Q
  by_cases hz : ∃ θ, angular P Q θ = 0
  · have hn : ¬ ∀ θ, angular P Q θ ≠ 0 := fun h => not_exists.mpr h hz
    simp only [hz, hn, true_and, false_and, or_false]
    exact dense_ray_lyapunov_iff hd a b hz
  · have hn := not_exists.mp hz
    rw [or_iff_right (fun h => hz h.1), and_iff_right hn]
    cases d with
    | zero => exact (Nat.lt_irrefl _ hd).elim
    | succ k =>
      exact rotating_lyapunov_iff (dense_homogeneous _ a) (dense_homogeneous _ b)
        (dense_smooth _ a) (dense_smooth _ b) hn

end PlanarHgas
