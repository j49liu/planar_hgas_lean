/-
Copyright 2026 Jun Liu. Licensed under Apache 2.0 (see CubicObstructionBasic.lean).
Adapted from HomogeneousObstruction/LocalAnalyticObstruction.lean in
https://github.com/j49liu/homogeneous-lyapunov-counterexample-lean
at 0e39542d3ec6a49b287df47ebeb85d129cf8b55c.
The namespace and imports have been adapted for PlanarHgas.
This excerpt retains only the local conditions and the germ theorem.
-/
import PlanarHgas.CubicObstructionAnalyticLeadingTerm
import PlanarHgas.CubicObstructionLeadingTermPositivity
import PlanarHgas.CubicObstructionFourierArgument

/-! The local real-analytic obstruction in Liu and Fitzsimmons, Theorem II.2(4). -/

namespace PlanarHgas.CubicObstruction

noncomputable section

/-- The local conditions displayed in main theorem item (4), including the
radius and its strict positivity. -/
def LocalAnalyticLyapunovConditions (V : Point → ℝ) (ρ : ℝ) : Prop :=
  AnalyticAt ℝ V 0 ∧
    V 0 = 0 ∧
    0 < ρ ∧
    (∀ z : Point, 0 < euclideanNorm z → euclideanNorm z < ρ → 0 < V z) ∧
    (∀ z : Point, 0 < euclideanNorm z → euclideanNorm z < ρ →
      functionLieDerivative V z ≤ 0)

/-- No local real-analytic Lyapunov germ satisfies the displayed conditions
of main theorem item (4). -/
theorem no_localAnalyticLyapunov
    (V : Point → ℝ) (ρ : ℝ) :
    ¬ LocalAnalyticLyapunovConditions V ρ := by
  rintro ⟨hV, hV0, hρ, hpos, hlie⟩
  obtain ⟨m, P, hm, hhom, hP_ne, hnonneg, hLP⟩ :=
    exists_leadingHomogeneousPolynomial hV hV0 hρ hpos hlie
  have hpd : PositiveDefinite P :=
    positiveDefinite_of_nonnegative_of_lieNonpositive
      hhom hm hP_ne hnonneg hLP
  exact no_positiveDefinite_homogeneous_polynomial P ⟨m, hhom⟩ hpd hLP

end

end PlanarHgas.CubicObstruction
