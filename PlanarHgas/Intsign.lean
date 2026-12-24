import PlanarHgas.IntegralField
import PlanarHgas.Homogenize

/-! The semantic direction from a rational integral to a homogeneous field.
The construction works over the reals, including a zero numerator. -/
namespace PlanarHgas
open Polynomial MeasureTheory

noncomputable def numeratorForm (A D : ℝ[X]) : Component :=
  homogenize D.natDegree (C (-(if 0 < D.eval 0 then 1 else -1)) * ((1 + X^2) * A))

private theorem numerator_eval {A D : ℝ[X]} (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (t : ℝ) :
    numeratorForm A D 1 t = -(if 0 < D.eval 0 then 1 else -1) * (1 + t^2) * A.eval t := by
  unfold numeratorForm
  rw [homogenize_eval]
  · rw [eval_mul, eval_C, eval_mul, eval_add, eval_one, eval_pow, eval_X, mul_assoc]
  · refine (natDegree_C_mul_le _ _).trans ?_
    rcases h with rfl | h
    · simp
    · have hdeg : (1 + X^2 : ℝ[X]).natDegree ≤ 2 :=
        natDegree_add_le_of_degree_le (by simp) (by simp)
      exact natDegree_mul_le.trans (by omega)

/-- The construction of Theorem 7.6. For a valid numerator and a denominator
with no real zeros the angular velocity never vanishes. In particular the
equality case is rejected by the strict GAS test. -/
theorem intsign_field {A D : ℝ[X]} (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hne : ∀ t : ℝ, D.eval t ≠ 0) :
    let U := numeratorForm A D
    let V := homogenize D.natDegree D
    let P := spinX U V
    let Q := spinY U V
    (∀ θ, angular P Q θ ≠ 0) ∧ Integrable (fun t : ℝ => A.eval t / D.eval t) ∧
    turnIntegral P Q = -2 * (∫ t : ℝ, A.eval t / D.eval t) ∧
    (GAS (field P Q) ↔ 0 < ∫ t : ℝ, A.eval t / D.eval t) := by
  have hD : D ≠ 0 := fun he => hne 0 (by simp [he])
  exact spin_integral_sign (U := numeratorForm A D) (V := homogenize D.natDegree D)
    (A := fun t => A.eval t) (D := fun t => D.eval t)
    (even_natDegree_of_no_real_roots hne)
    (dense_homogeneous _ _) (dense_homogeneous _ _) (dense_smooth _ _) (dense_smooth _ _)
    (numerator_eval h) (homogenize_eval le_rfl) (homogenize_top hD) hne

end PlanarHgas
