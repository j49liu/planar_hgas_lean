import PlanarHgas.ThresholdExamples

/-! The original rational interval in the quintic example already
isolates its root on the closed diameter disk. -/

namespace PlanarHgas
open Polynomial Set

noncomputable section

def quinticComplex (z : ℂ) := z^5 - z + 1
def quinticDisk : Set ℂ := {z | ‖z + 23/20‖ ≤ 3/20}

variable {z w : ℂ}

private theorem disk_coords (h : z ∈ quinticDisk) :
    1 ≤ -z.re ∧ |z.re| ≤ 13/10 ∧ |z.im| ≤ 3/20 := by
  have hre := (Complex.abs_re_le_norm _).trans h
  have him := (Complex.abs_im_le_norm _).trans h
  norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply] at hre him
  obtain ⟨hl,hu⟩ := abs_le.mp hre
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,him⟩

-- Pair the factors. In every pair the real part is large and
-- positive, and the imaginary part stays small.
private theorem pair_bounds (hz : z ∈ quinticDisk) (hw : w ∈ quinticDisk) :
    9/10 ≤ (z*w).re ∧ |(z*w).im| ≤ 1/2 := by
  obtain ⟨hz₁,hz₂,hz₃⟩ := disk_coords hz
  obtain ⟨hw₁,hw₂,hw₃⟩ := disk_coords hw
  constructor
  · rw [Complex.mul_re]
    have hr := mul_le_mul hz₁ hw₁ zero_le_one (zero_le_one.trans hz₁)
    have hi := mul_le_mul hz₃ hw₃ (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hi
    linarith only [hr,(le_abs_self _).trans hi]
  · rw [Complex.mul_im]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hz₂ hw₃ (abs_nonneg _) (by norm_num))
      (mul_le_mul hz₃ hw₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

private theorem four_bounds {a b c d : ℂ} (ha : a ∈ quinticDisk) (hb : b ∈ quinticDisk)
    (hc : c ∈ quinticDisk) (hd : d ∈ quinticDisk) :
    1/2 < (a*b*(c*d)).re := by
  obtain ⟨h₁,h₂⟩ := pair_bounds ha hb
  obtain ⟨h₃,h₄⟩ := pair_bounds hc hd
  rw [Complex.mul_re]
  have hr := mul_le_mul h₁ h₃ (by norm_num) ((by norm_num : (0:ℝ) ≤ 9/10).trans h₁)
  have hi := mul_le_mul h₂ h₄ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hi
  linarith only [hr,(le_abs_self _).trans hi]

theorem quintic_deriv_pos (hz : z ∈ quinticDisk) : 0 < (deriv quinticComplex z).re := by
  have hd : HasDerivAt quinticComplex (5*z^4-1) z := by
    convert! (((hasDerivAt_id' z).fun_pow 5).fun_sub (hasDerivAt_id' z)).add_const (1:ℂ) using 1
    norm_num
  rw [hd.deriv,show z^4 = z*z*(z*z) by ring]
  have h := four_bounds hz hz hz hz
  rw [Complex.sub_re, Complex.mul_re]
  norm_num at h ⊢
  linarith

/-- The divided difference is a sum of five products of four factors,
minus 1. Its real part is strictly positive even at the boundary. -/
theorem quintic_injective : InjOn quinticComplex quinticDisk := by
  intro z hz w hw he
  let Δ := z*z*(z*z) + z*z*(z*w) + z*z*(w*w) + z*w*(w*w) + w*w*(w*w) - 1
  have hpos : 0 < Δ.re := by
    simp only [Δ,Complex.sub_re,Complex.add_re,Complex.one_re]
    linarith only [four_bounds hz hz hz hz, four_bounds hz hz hz hw, four_bounds hz hz hw hw,
      four_bounds hz hw hw hw, four_bounds hw hw hw hw]
  have hne : Δ ≠ 0 := by intro h; simp [h] at hpos
  have hh : (z-w)*Δ = quinticComplex z - quinticComplex w := by
    unfold Δ quinticComplex
    ring
  rw [he,sub_self] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hne)

/-- The center and radius computed from the endpoints of the label
give precisely the disk used in the integral construction. -/
theorem quintic_disk_test (z : ℂ) :
    diskTest quinticLabel.left quinticLabel.right z = (3/20)^2 - ‖z + 23/20‖^2 := by
  rw [Complex.sq_norm]
  norm_num [diskTest,quinticLabel,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  ring

theorem quintic_disk_root {α : ℝ} (h : quinticLabel.represents α) :
    ‖(α:ℂ) + 23/20‖ < 3/20 ∧ quinticComplex α = 0 ∧
      ∀ z ∈ quinticDisk, quinticComplex z = 0 → z = (α:ℂ) := by
  have he : quinticComplex α = 0 := by
    have hα : α^5 - α + 1 = 0 := by simpa [quinticLabel] using h.2.2.2.1
    unfold quinticComplex
    exact_mod_cast hα
  have hi : ‖(α:ℂ) + 23/20‖ < 3/20 := by
    have hm := h.1
    norm_num [quinticLabel] at hm
    rw [show (α:ℂ) + 23/20 = ↑(α + 23/20 : ℝ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [hm.1,hm.2]
  exact ⟨hi,he,fun z hz hez => quintic_injective hz hi.le (hez.trans he.symm)⟩

def quinticRat : ℚ[X] := quinticLabel.poly.map (algebraMap ℤ ℚ)

/-- A Bézout identity proves that no root is repeated. -/
theorem quintic_separable : quinticRat.Separable := by
  let U : ℚ[X] := 64*X^3 + 80*X^2 + 100*X + 125
  have he : 25*U * quinticRat + (256 - 5*X*U) * quinticRat.derivative = 2869 := by
    norm_num [U,quinticRat,quinticLabel,derivative_X_pow]
    rw [C_ofNat]
    ring
  refine ⟨C (2869 : ℚ)⁻¹ * (25*U), C (2869 : ℚ)⁻¹ * (256 - 5*X*U), ?_⟩
  rw [mul_assoc,mul_assoc (C _), ← mul_add,he,← C_ofNat,← C_mul,inv_mul_cancel₀ (by norm_num),C_1]

theorem quintic_other_roots {α : ℝ} (h : quinticLabel.represents α) :
    ∀ z ∈ (quinticRat.map (algebraMap ℚ ℂ)).roots,
      z ≠ (α : ℂ) → diskTest quinticLabel.left quinticLabel.right z < 0 := by
  intro z hz hne
  have he : quinticComplex z = 0 := by
    have hr := Polynomial.isRoot_of_mem_roots hz
    simpa [quinticComplex,quinticRat,quinticLabel,IsRoot] using hr
  have hgt : 3/20 < ‖z + 23/20‖ :=
    lt_of_not_ge fun hm => hne ((quintic_disk_root h).2.2 z hm he)
  rw [quintic_disk_test, sub_neg]
  exact pow_lt_pow_left₀ hgt (by norm_num) (by decide)

/-- The unrefined diameter gives a degree-14 denominator for the
single-root integral, before including the rational offset. -/
theorem quintic_root_polynomials {α : ℝ} (h : quinticLabel.represents α) :
    ∃ A D : ℚ[X], D.natDegree = 14 ∧ A.natDegree ≤ 12 ∧
      (∀ t : ℝ, 0 < (D.map (algebraMap ℚ ℝ)).eval t) ∧
      (∫ t : ℝ, (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t) =
        Real.pi * (20 * α / 3) := by
  have hd : quinticRat.natDegree = 5 := by
    rw [quinticRat,natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
      quintic_degree]
  have he : (quinticRat.map (algebraMap ℚ ℂ)).eval (α : ℂ) = 0 := by
    simpa [quinticRat,quinticLabel,quinticComplex] using (quintic_disk_root h).2.1
  have hv : quinticRat.eval quinticLabel.right ≠ 0 := by norm_num [quinticRat,quinticLabel]
  obtain ⟨A,D,hD,hA,hp,hi⟩ := root_polynomials quintic_separable.ne_zero quintic_separable
    he h.1.1 h.1.2 hv (quintic_other_roots h)
  rw [hd] at hD hA
  refine ⟨A,D,hD,hA,hp,hi.trans ?_⟩
  norm_num [quinticLabel]
  ring

end
end PlanarHgas
