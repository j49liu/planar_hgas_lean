import PlanarHgas.ChartPolynomial
import PlanarHgas.Tangent
import PlanarHgas.Criterion

/-! Lemma 4.1 and the rotating branch of the reduction to INTSIGN. -/

namespace PlanarHgas
open MeasureTheory

/-- The tangent chart for a dense field of odd degree without invariant rays. -/
theorem dense_tangent {d : ℕ} (hd : Odd d) (a b : Fin (d + 1) → ℝ)
    (hne : ∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :
    let A := polyA d a b
    let B := polyB d a b
    let D := polyD d a b
    B.eval 0 ≠ 0 ∧ B.natDegree = d + 1 ∧ D.natDegree = d + 3 ∧ A.natDegree ≤ d + 1 ∧
      (∀ t, D.eval t ≠ 0) ∧ Integrable (fun t : ℝ => A.eval t / D.eval t) ∧
      turnIntegral (dense d a) (dense d b) =
        2 * (if 0 < B.eval 0 then 1 else -1) * ∫ t : ℝ, A.eval t / D.eval t := by
  have hv := vertical_ne_zero hne
  have hP := dense_homogeneous d a
  have hQ := dense_homogeneous d b
  refine ⟨?_, polyB_natDegree d a b hv, polyD_natDegree d a b hv,
    polyA_natDegree_le d a b, ?_, ?_⟩
  · rw [polyB_eval]
    exact chartB_ne_zero hP hQ hne 0
  · intro t
    rw [polyD_eval]
    exact chartD_ne_zero hP hQ hne t
  · simp only [polyA_eval, polyB_eval, polyD_eval]
    exact tangent_substitution hd hP hQ (dense_smooth d a).continuous
      (dense_smooth d b).continuous hne

/-- Reversing the oriented numerator converts the GAS test to strict
positivity of the integral, including when the trajectory rotates clockwise. -/
theorem gas_iff_chart_integral {d : ℕ} (hd : Odd d) (a b : Fin (d + 1) → ℝ)
    (hne : ∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :
    let A := polyA d a b
    let B := polyB d a b
    let D := polyD d a b
    let σ : ℝ := if 0 < B.eval 0 then 1 else -1
    GAS (field (dense d a) (dense d b)) ↔ 0 < (∫ t : ℝ, (-σ * A.eval t) / D.eval t) := by
  intro A B D σ
  have hgas := dense_gas_iff hd.pos a b
  dsimp only at hgas
  have hno : ¬ ∃ θ, angular (dense d a) (dense d b) θ = 0 := not_exists.mpr hne
  obtain ⟨_, _, _, _, _, _, hturn⟩ := dense_tangent hd a b hne
  rw [hgas, or_iff_right (fun h => hno h.1), and_iff_right hne, hturn]
  simp_rw [mul_div_assoc (-σ)]
  rw [integral_const_mul, neg_mul, neg_pos, mul_assoc]
  exact ⟨fun h => neg_of_mul_neg_right h zero_le_two, mul_neg_of_pos_of_neg zero_lt_two⟩

end PlanarHgas
