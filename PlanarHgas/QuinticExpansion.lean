import PlanarHgas.QuinticData

/-! Expansion of the two complex polynomials in the disk substitution.
Keeping the real and imaginary parts separate also checks the two
coefficient scales in the example. -/
namespace PlanarHgas.Quintic
open Complex

noncomputable section

def z (t : ℝ) : ℂ := -(t : ℂ) + I * (-13/10)
def w (t : ℝ) : ℂ := (t : ℂ) + I

def N (t : ℝ) : ℂ :=
  (((-4*t^5 + 733*t^3/10 - 26081*t/400 : ℝ) : ℂ) +
   I * ((-136*t^4/5 + 1961*t^2/20 - 345293/20000 : ℝ) : ℂ))

def M (t : ℝ) : ℂ :=
  (((t^7 - 129*t^5/10 + 1759*t^3/2000 + 147659*t/25000 : ℝ) : ℂ) +
   I * ((29*t^6/5 - 1223*t^4/100 - 774393*t^2/100000 + 141293/100000 : ℝ) : ℂ))

private theorem ipow :
    I^2 = -1 ∧ I^3 = -I ∧ I^4 = 1 ∧ I^5 = I ∧ I^6 = -1 ∧ I^7 = -I := by
  norm_num [pow_succ]

theorem N_eq (t : ℝ) : N t = 5 * z t^5 - z t * w t^4 := by
  obtain ⟨h₂,h₃,h₄,h₅,_,_⟩ := ipow
  unfold N z w
  push_cast
  ring_nf
  simp only [h₂,h₃,h₄,h₅]
  ring

theorem M_eq (t : ℝ) : M t = (z t^5 - z t * w t^4 + w t^5) * w t^2 := by
  obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇⟩ := ipow
  unfold M z w
  push_cast
  ring_nf
  simp only [h₂,h₃,h₄,h₅,h₆,h₇]
  ring

theorem D_pos (t : ℝ) : 0 < D t := by unfold D; positivity

theorem D_eq (t : ℝ) : D t = 10^10 * ((1+t^2) * normSq (M t)) := by
  simp only [D, M, normSq_apply, add_re, add_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
  ring

theorem A_eq (t : ℝ) :
    A t = 12 * 10^10 * (7/6 * normSq (M t) + (1+t^2) * (3/20) *
      ((N t).re * (M t).re + (N t).im * (M t).im)) := by
  simp only [A, N, M, normSq_apply, add_re, add_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
  ring

theorem ratio (t : ℝ) :
    A t / D t = 14 * (1+t^2)⁻¹ + (9/5) * (N t / M t).re := by
  have hm : normSq (M t) ≠ 0 := by
    intro h
    have hp := D_pos t
    rw [D_eq, h, mul_zero, mul_zero] at hp
    exact lt_irrefl _ hp
  rw [A_eq, D_eq, Complex.div_re]
  have ht : 1+t^2 ≠ 0 := by positivity
  field_simp
  ring

end
end PlanarHgas.Quintic
