import PlanarHgas.QuasiTurn
import PlanarHgas.Criterion

/-! Regularity of the weighted polynomials and of the parametrization
of the weighted circle used in the stability criterion. -/

namespace PlanarHgas.Quasi

variable {p q : ℕ} {k : ℤ} {P : Component} {u v : ℝ → ℝ} {T : ℝ}

theorem Weight.smooth (hP : Weight p q k P) :
    ContDiff ℝ 1 (fun z : Plane => P z.1 z.2) := by
  induction hP with
  | zero => exact contDiff_const
  | monomial => fun_prop
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Turn.smooth (h : Turn p q u v T) : ContDiff ℝ 1 u ∧ ContDiff ℝ 1 v := by
  have hu : Differentiable ℝ u := fun t => (h.du t).differentiableAt
  have hv : Differentiable ℝ v := fun t => (h.dv t).differentiableAt
  refine ⟨contDiff_one_iff_deriv.mpr ⟨hu, ?_⟩, contDiff_one_iff_deriv.mpr ⟨hv, ?_⟩⟩
  · rw [show deriv u = fun t => -2 * p * v t ^ (2 * p - 1) from
      funext fun t => (h.du t).deriv]
    exact continuous_const.mul (hv.continuous.pow _)
  · rw [show deriv v = fun t => 2 * q * u t ^ (2 * q - 1) from
      funext fun t => (h.dv t).deriv]
    exact continuous_const.mul (hu.continuous.pow _)

end PlanarHgas.Quasi
