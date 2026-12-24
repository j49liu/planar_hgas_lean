import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A point of the diameter disk is sent to the upper half-plane by the
inverse of the parametrisation in Theorem 7.6. -/
namespace PlanarHgas
open Complex Polynomial

noncomputable def circlePoint (u v t : ℝ) : ℂ :=
  ((v : ℂ) * t + I * u) / ((t : ℂ) + I)

noncomputable def circlePole (u v : ℝ) (z : ℂ) : ℂ :=
  I * (z - u) / ((v : ℂ) - z)

noncomputable def diskTest (u v : ℝ) (z : ℂ) : ℝ :=
  (z.re - u) * (v - z.re) - z.im ^ 2

theorem circlePole_im (u v : ℝ) (z : ℂ) :
    (circlePole u v z).im = diskTest u v z / normSq ((v : ℂ) - z) := by
  rw [circlePole, div_im, ← sub_div]
  simp only [diskTest, I_mul_re, I_mul_im, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

theorem circle_den_ne (t : ℝ) : (t : ℂ) + I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

theorem circle_factor {u v : ℝ} {z : ℂ} (hv : (v : ℂ) ≠ z) (t : ℝ) :
    circlePoint u v t - z = ((v : ℂ) - z) * ((t : ℂ) - circlePole u v z) / ((t : ℂ) + I) := by
  have h := circle_den_ne t
  have h' := sub_ne_zero.mpr hv
  unfold circlePoint circlePole
  field_simp
  ring

theorem real_sub_pole_ne {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) - z ≠ 0 := by
  intro h
  exact hz (by rw [← sub_eq_zero.mp h, ofReal_im])

theorem circlePoint_ne {u v : ℝ} {z : ℂ} (hv : (v : ℂ) ≠ z)
    (hz : (circlePole u v z).im ≠ 0) (t : ℝ) : circlePoint u v t ≠ z := by
  apply sub_ne_zero.mp
  rw [circle_factor hv]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv) (real_sub_pole_ne hz t)) (circle_den_ne t)

/-- The pulled-back logarithmic derivative for one root. The double pole
at −i integrates to zero. The two simple poles cancel at infinity. -/
theorem circle_summand {u v : ℝ} {z : ℂ} (hv : (v : ℂ) ≠ z)
    (hz : (circlePole u v z).im ≠ 0) (t : ℝ) :
    (I * ((v : ℂ) - u)) * (circlePoint u v t * (1 / (circlePoint u v t - z)) /
      ((t : ℂ) + I) ^ 2) =
    I * ((v : ℂ) - u) * (1 / ((t : ℂ) - -I)^2) +
      z * (1 / ((t : ℂ) - circlePole u v z) - 1 / ((t : ℂ) - -I)) := by
  have h := circle_den_ne t
  have h' := real_sub_pole_ne hz t
  have hv' := sub_ne_zero.mpr hv
  rw [circle_factor hv, sub_neg_eq_add]
  have e : ((v : ℂ) - z) * circlePole u v z = I * (z - u) := mul_div_cancel₀ _ hv'
  unfold circlePoint
  field_simp
  linear_combination (I * (v - u) - z * (t + I)) * e

end PlanarHgas
