import PlanarHgas.HermiteInteger

/-! The proper simple-pole part of a Hermite reduction is unique up to
the same nonzero scalar on its numerator and denominator. -/

namespace PlanarHgas.Hermite.Reduction

open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A D G B P R g b p r : K[X]}

private theorem numerator_eq (hd : D ≠ 0)
    (h : Reduction A D G B P R) (h' : Reduction A D G B p r) : R = r := by
  have hg := left_ne_zero_of_mul (h.factor ▸ hd : G * B ≠ 0)
  have he : ((P - p).derivative * G - (P - p) * G.derivative) * B = (r - R) * G ^ 2 := by
    rw [map_sub]
    linear_combination h'.identity - h.identity
  have hdvd : G * G ∣ ((P - p).derivative * G - (P - p) * G.derivative) * B := by
    rw [he, ← sq]
    exact dvd_mul_left _ _
  have hdif : P - p = 0 := eq_zero_of_dvd_of_degree_lt
    (no_simple_derivative hg h.separable.squarefree hdvd)
    ((degree_sub_le _ _).trans_lt (max_lt h.primitive h'.primitive))
  rw [hdif, map_zero, zero_mul, zero_mul, sub_zero, zero_mul] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hg))).symm

/-- Changing the normalization of the square-free denominator multiplies
the reduced numerator by the same scalar. -/
theorem proportional (hd : D ≠ 0) (h : Reduction A D G B P R)
    (h' : Reduction A D g b p r) :
    C b.leadingCoeff * B = C B.leadingCoeff * b ∧
    C b.leadingCoeff * R = C B.leadingCoeff * r := by
  have div {g₁ g₂ b₁ b₂ p₁ p₂ r₁ r₂ : K[X]}
      (h₁ : Reduction A D g₁ b₁ p₁ r₁) (h₂ : Reduction A D g₂ b₂ p₂ r₂) : b₁ ∣ b₂ := by
    obtain ⟨n, hn⟩ := h₂.cover
    have hm : b₁ ∣ D := by rw [h₁.factor]; exact dvd_mul_left _ _
    exact h₁.separable.squarefree.isRadical n _ (hm.trans hn)
  obtain ⟨u, hu⟩ := dvd_dvd_iff_associated.mp ⟨div h h', div h' h⟩
  obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← he, mul_comm] at hu
  have hs := h.rescale hc.ne_zero
  rw [hu] at hs
  have hg : C c⁻¹ * G = g := mul_right_cancel₀ h'.separable.ne_zero
    (hs.factor.symm.trans h'.factor)
  rw [hg] at hs
  have hr := numerator_eq hd hs h'
  have hl := congrArg leadingCoeff hu
  rw [leadingCoeff_mul, leadingCoeff_C] at hl
  rw [← hl, map_mul, ← hu, ← hr]
  constructor <;> ring

end PlanarHgas.Hermite.Reduction
