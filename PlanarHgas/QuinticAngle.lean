import PlanarHgas.QuinticDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The explicit sector enclosing the disk in the quintic example. -/

namespace PlanarHgas
open Real

theorem quintic_disk_sector {z : ℂ} (hz : z ∈ quinticDisk) :
    |(-z).arg| ≤ arctan (3/20) ∧ arctan (3/20) < π/12 ∧ 1 ≤ ‖z‖ := by
  have hre := (Complex.abs_re_le_norm _).trans hz
  have him := (Complex.abs_im_le_norm _).trans hz
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre him
  have hr : 1 ≤ (-z).re := by
    rw [Complex.neg_re]
    linarith [(abs_le.mp hre).2]
  have hp : 0 < (-z).re := zero_lt_one.trans_le hr
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have hh : |(-z).im / (-z).re| ≤ 3/20 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, Complex.neg_im, abs_neg]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← arctan_tan ha.1 ha.2, Complex.tan_arg, abs_le, ← arctan_neg,
      arctan_le_arctan_iff, arctan_le_arctan_iff]
    exact abs_le.mp hh
  · have h := le_tan (x := arctan (3/20)) (by
      rw [← arctan_zero, arctan_le_arctan_iff]
      norm_num) (arctan_lt_pi_div_two _)
    rw [tan_arctan] at h
    linarith [pi_gt_three]
  · simpa [abs_of_pos hp] using hr.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem quintic_deriv_real_pos {x : ℝ} (hx : x ∈ Set.Ioo (-13/10) (-1)) :
    0 < deriv quinticValue x := by
  have hd := (((hasDerivAt_id' x).fun_pow 5).fun_sub (hasDerivAt_id' x)).add_const (1 : ℝ)
  unfold quinticValue
  rw [hd.deriv]
  norm_num
  have he : 1 < x^2 := by nlinarith [hx.2]
  nlinarith [sq_nonneg (x^2-1)]

end PlanarHgas
