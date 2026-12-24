import PlanarHgas.QuasiFamilies
import PlanarHgas.Examples

/-! Example 8.10. The type (3,1) pullback of the Liu–Fitzsimmons cubic. -/
namespace PlanarHgas.Quasi
open Real

noncomputable def cubicPullP (x y : ℝ) :=
  y^2 * (4*x^3 - x^2*y^3 - 6*x*y^6 - y^9)

noncomputable def cubicPullQ (x y : ℝ) :=
  (x^3 + 4*x^2*y^3 + x*y^6 - 6*y^9) / 3

private theorem cubic_weights : Homogeneous 3 lfCubicP ∧ Homogeneous 3 lfCubicQ := by
  let a : Fin 4 → ℝ := ![4,-1,-6,-1]
  let b : Fin 4 → ℝ := ![1,4,1,-6]
  have e₁ : lfCubicP = dense 3 a := by
    funext x y
    simp [dense,Fin.sum_univ_succ,lfCubicP,a]
    ring
  have e₂ : lfCubicQ = dense 3 b := by
    funext x y
    simp [dense,Fin.sum_univ_succ,lfCubicQ,b]
    ring
  rw [e₁,e₂]
  exact ⟨dense_weight _ _,dense_weight _ _⟩

theorem cubic_pullback :
    Weight 3 1 (3 + 8) cubicPullP ∧ Weight 3 1 (1 + 8) cubicPullQ ∧
    Rotating 3 1 cubicPullP cubicPullQ ∧ GAS (field cubicPullP cubicPullQ) ∧
    ∀ u v T, Turn 3 1 u v T → turn 3 1 cubicPullP cubicPullQ u v T = -2 * π / 3 := by
  have e₁ : cubicPullP = pullback₁ 3 1 lfCubicP := by
    funext x y
    norm_num [cubicPullP,pullback₁,lfCubicP]
    left; ring
  have e₂ : cubicPullQ = pullback₂ 3 1 lfCubicQ := by
    funext x y
    norm_num [cubicPullQ,pullback₂,lfCubicQ]
    ring
  rw [e₁,e₂]
  obtain ⟨_,hP,hQ,B,h₁,h₂⟩ := pullback (by decide : 0 < 3) (by decide : 0 < 1)
    (by decide) cubic_weights.1 cubic_weights.2
  have hp : Odd 3 := by decide
  have hr : Rotating 3 1 (pullback₁ 3 1 lfCubicP) (pullback₂ 3 1 lfCubicQ) := by
    apply (B.rotating_iff hp odd_one).mpr
    intro x y hs
    rw [Reduction.Kcirc,h₁,h₂]
    have he : x * lfCubicQ x y - y * lfCubicP x y = (x^2 + y^2)^2 := by
      unfold lfCubicP lfCubicQ
      ring
    rw [he,hs,one_pow]
    exact one_ne_zero
  have hg := (B.rotating_odd_gas hp odd_one (by decide) hP hQ hr).2
  rw [h₁,h₂] at hg
  refine ⟨hP,hQ,hr,hg.mpr lf_cubic_gas,fun u v T h => ?_⟩
  have he : (∫ t in (0 : ℝ)..2 * π, B.integrand t) = turnIntegral lfCubicP lfCubicQ := by
    unfold Reduction.integrand Reduction.Kcirc Reduction.Ncirc
    rw [h₁,h₂]
    rfl
  rw [B.odd_integral hp odd_one hr h,he,lf_cubic_turn]
  norm_num

end PlanarHgas.Quasi
