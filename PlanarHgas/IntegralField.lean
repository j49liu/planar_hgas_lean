import PlanarHgas.Spin
import PlanarHgas.Tangent

/-! The rotating field constructed from a rational integral in Theorem 7.6. -/
namespace PlanarHgas
open MeasureTheory

private theorem chart_spin {U V : Component} {A D : ℝ → ℝ} {σ : ℝ}
    (hu : ∀ t, U 1 t = -σ * (1 + t ^ 2) * A t) (hv : ∀ t, V 1 t = D t)
    (t : ℝ) :
    chartA (spinX U V) (spinY U V) t / chartD (spinX U V) (spinY U V) t =
      -σ * (A t / D t) := by
  have h : 1 + t ^ 2 ≠ 0 := by positivity
  unfold chartD chartA chartB spinX spinY
  rw [hu t, hv t]
  have hnum : 1 * (-σ * (1 + t ^ 2) * A t) - t * D t +
      t * (t * (-σ * (1 + t ^ 2) * A t) + 1 * D t) =
      (1 + t^2)^2 * (-σ * A t) := by ring
  have hden : (1 + t ^ 2) * (t * (-σ * (1 + t ^ 2) * A t) + 1 * D t -
      t * (1 * (-σ * (1 + t ^ 2) * A t) - t * D t)) =
      (1 + t^2)^2 * D t := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ h), mul_div_assoc]

variable {d : ℕ} {U V : Component} {A D : ℝ → ℝ}

theorem spin_integral_sign (hd : Even d)
    (hU : ∀ r x y : ℝ, U (r*x) (r*y) = r^d * U x y)
    (hV : ∀ r x y : ℝ, V (r*x) (r*y) = r^d * V x y)
    (cu : ContDiff ℝ 1 (fun p : Plane => U p.1 p.2))
    (cv : ContDiff ℝ 1 (fun p : Plane => V p.1 p.2))
    (hu : ∀ t, U 1 t = -(if 0 < D 0 then 1 else -1) * (1 + t^2) * A t)
    (hv : ∀ t, V 1 t = D t) (h0 : V 0 1 ≠ 0) (hne : ∀ t, D t ≠ 0) :
    let P := spinX U V
    let Q := spinY U V
    (∀ θ, angular P Q θ ≠ 0) ∧ Integrable (fun t => A t / D t) ∧
    turnIntegral P Q = -2 * (∫ t, A t / D t) ∧
    (GAS (field P Q) ↔ 0 < ∫ t, A t / D t) := by
  let P := spinX U V
  let Q := spinY U V
  have rot := spin_nonzero hV h0 (fun t => (hv t).symm ▸ hne t) U
  have hP := spinX_homogeneous hU hV
  have hQ := spinY_homogeneous hU hV
  have cp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2) :=
    (contDiff_fst.mul cu).sub (contDiff_snd.mul cv)
  have cq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2) :=
    (contDiff_snd.mul cu).add (contDiff_fst.mul cv)
  have hodd : Odd (d+1) := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨k, by omega⟩
  obtain ⟨hint, heq⟩ := tangent_substitution hodd hP hQ cp.continuous cq.continuous rot
  have hz : chartB P Q 0 = D 0 := by simp [chartB, P, Q, spinY, hv]
  change turnIntegral P Q = 2 * (if 0 < chartB P Q 0 then 1 else -1) * _ at heq
  rw [hz] at heq
  simp only [chart_spin hu hv, integral_const_mul] at hint heq
  have he : turnIntegral P Q = -2 * (∫ t, A t / D t) := by
    rw [heq]
    split <;> ring
  refine ⟨rot, ?_, he, ?_⟩
  · split at hint <;> simpa using hint
  · rw [gas_iff_polar_test hP hQ cp cq, he]
    have hn : ¬ (∃ θ, angular P Q θ = 0) := not_exists.mpr rot
    constructor
    · rintro (⟨hz', _⟩ | ⟨_, hlt⟩)
      · exact (hn hz').elim
      · linarith
    · intro hh
      exact Or.inr ⟨rot, by linarith⟩

end PlanarHgas
