import PlanarHgas.Examples
import PlanarHgas.CubicObstructionLocal

/-!
# The cubic example in Section 4

We transfer the local obstruction of Liu and Fitzsimmons, Theorem II.2(4),
from the coordinate space `Fin 2 → ℝ` to the phase space `Plane`.
The proof of the obstruction in the imported modules is adapted from Jun Liu's
formalization. See `CubicObstructionBasic` for the source and license.
-/

namespace PlanarHgas

noncomputable section

/-- The weak Lyapunov inequalities on a punctured Euclidean ball. We impose
regularity separately, either by analyticity at the origin or by polynomiality. -/
def LocalLyapunovInequalities (F : Plane → Plane) (V : Plane → ℝ) : Prop :=
  V 0 = 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Plane, 0 < length2 z → length2 z < ρ →
    0 < V z ∧ fderiv ℝ V z (F z) ≤ 0

namespace CubicObstruction

private def toPlane : Point →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

private theorem toPlane_field (z : Point) :
    toPlane (fieldValue z) = field lfCubicP lfCubicQ (toPlane z) :=
  Prod.ext (evalAt_field₁ z) (evalAt_field₂ z)

private theorem toPlane_length (z : Point) : length2 (toPlane z) = euclideanNorm z := rfl

private theorem analytic_eval (p : MvPolynomial (Fin 2) ℝ) :
    AnalyticAt ℝ (fun z : Plane => MvPolynomial.eval ![z.1, z.2] p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hx : AnalyticAt ℝ (fun z : Plane => ![z.1, z.2] i) 0 := by
      fin_cases i
      · exact analyticAt_fst
      · exact analyticAt_snd
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul hx

end CubicObstruction

open CubicObstruction

/-- Even a nonpositive Lie derivative is impossible for a positive definite
real-analytic germ at the origin of the Liu–Fitzsimmons example. -/
theorem lf_cubic_no_analytic :
    ¬ ∃ V : Plane → ℝ, AnalyticAt ℝ V 0 ∧
      LocalLyapunovInequalities (field lfCubicP lfCubicQ) V := by
  rintro ⟨V, ha, h0, ρ, hρ, hV⟩
  -- Restrict the ball to ensure differentiability at every point used in the chain rule.
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  have ac : AnalyticAt ℝ V (toPlane 0) := by rw [map_zero]; exact ha
  apply no_localAnalyticLyapunov (V ∘ toPlane) (min ε ρ)
  refine ⟨ac.comp (toPlane.analyticAt _), by simp [h0], lt_min hε hρ, ?_, ?_⟩
  · intro z hz hzr
    rw [← toPlane_length] at hz hzr
    exact (hV (toPlane z) hz (lt_min_iff.mp hzr).2).1
  · intro z hz hzr
    rw [← toPlane_length] at hz hzr
    have hd : DifferentiableAt ℝ V (toPlane z) := by
      apply AnalyticAt.differentiableAt
      apply hh
      rw [dist_zero_right]
      exact (norm_le_length2 _).trans_lt (lt_min_iff.mp hzr).1
    rw [functionLieDerivative, fderiv_comp z hd toPlane.differentiableAt,
      toPlane.fderiv, ContinuousLinearMap.comp_apply, toPlane_field]
    exact (hV (toPlane z) hz (lt_min_iff.mp hzr).2).2

/-- No real polynomial of any degree satisfies the Lyapunov inequalities
even locally for this cubic field. -/
theorem lf_cubic_no_polynomial :
    ¬ ∃ p : MvPolynomial (Fin 2) ℝ, LocalLyapunovInequalities (field lfCubicP lfCubicQ)
      (fun z : Plane => MvPolynomial.eval ![z.1, z.2] p) := by
  rintro ⟨p, hp⟩
  exact lf_cubic_no_analytic ⟨_, analytic_eval p, hp⟩

/-- The Section 4 cubic is globally asymptotically stable but has neither a
local real-analytic Lyapunov function nor a polynomial one. -/
theorem lf_cubic_obstruction :
    GAS (field lfCubicP lfCubicQ) ∧
    (¬ ∃ V : Plane → ℝ, AnalyticAt ℝ V 0 ∧
      LocalLyapunovInequalities (field lfCubicP lfCubicQ) V) ∧
    (¬ ∃ p : MvPolynomial (Fin 2) ℝ, LocalLyapunovInequalities (field lfCubicP lfCubicQ)
      (fun z : Plane => MvPolynomial.eval ![z.1, z.2] p)) :=
  ⟨lf_cubic_gas, lf_cubic_no_analytic, lf_cubic_no_polynomial⟩

end

end PlanarHgas
