import PlanarHgas.QuasiAngle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp

/-! Integral comparison over one return of the auxiliary tangent field. -/

namespace PlanarHgas.Quasi
open Set Real

noncomputable def turn (p q : ℕ) (P Q : Component) (u v : ℝ → ℝ) (T : ℝ) :=
  ∫ t in (0 : ℝ)..T,
    (N p q P Q (u t) (v t) / (p * q : ℝ)) / |K p q P Q (u t) (v t) / (2 * p * q : ℝ)|

variable {p q d : ℕ} {P Q : Component} {u v : ℝ → ℝ} {T : ℝ}

namespace Reduction

variable (L : Reduction p q d P Q)

noncomputable def integrand (t : ℝ) :=
  L.Ncirc (cos t) (sin t) / |L.Kcirc (cos t) (sin t)|

-- In the even case the angular denominator need only be nonzero on
-- the image semicircle. The substitution allows the speed to vanish.
theorem integrand_continuous (hp : 0 < p) (hq : 0 < q) (hr : Rotating p q P Q)
    (h : Turn p q u v T) :
    ContinuousOn L.integrand (angle p q u v '' uIcc 0 T) := by
  have h₁ : Continuous (fun t => L.G₁ (cos t) (sin t)) :=
    L.homogeneous.1.continuous.comp (continuous_cos.prodMk continuous_sin)
  have h₂ : Continuous (fun t => L.G₂ (cos t) (sin t)) :=
    L.homogeneous.2.continuous.comp (continuous_cos.prodMk continuous_sin)
  apply ((continuous_cos.mul h₁).add (continuous_sin.mul h₂)).continuousOn.div
    ((continuous_cos.mul h₂).sub (continuous_sin.mul h₁)).abs.continuousOn
  rintro _ ⟨t, _, rfl⟩
  apply abs_ne_zero.mpr
  change L.Kcirc (cos (angle p q u v t)) (sin (angle p q u v t)) ≠ 0
  obtain ⟨hx, hy⟩ := h.coordinates hp hq t
  rw [← hx, ← hy, ← L.angular hp hq]
  exact hr _ _ (h.onS hp hq t)

theorem integral_substitution (hp : 0 < p) (hq : 0 < q) (hr : Rotating p q P Q)
    (h : Turn p q u v T) :
    turn p q P Q u v T =
      (∫ t in (0 : ℝ)..angle p q u v T, L.integrand t) / (p * q : ℝ) := by
  have hchange := intervalIntegral.integral_comp_mul_deriv'
    (fun t _ => h.dangle t) h.speed_continuous.continuousOn (L.integrand_continuous hp hq hr h)
  have h0 : angle p q u v 0 = 0 := by simp [angle]
  rw [h0] at hchange
  rw [turn, ← hchange, div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  obtain ⟨hx, hy⟩ := h.coordinates hp hq t
  have hk : L.Kcirc (u t ^ q) (v t ^ p) ≠ 0 := by
    rw [← L.angular hp hq]
    exact hr _ _ (h.onS hp hq t)
  simp only [Function.comp_apply, integrand, ← hx, ← hy, speed,
    L.radial hp hq, L.angular hp hq, abs_div, abs_of_pos (by positivity : 0 < (2 * p * q : ℝ))]
  have hk' := abs_ne_zero.mpr hk
  field_simp

/-- Proposition 8.6. For odd weights the weighted integral equals the
ordinary integral of the reduced field divided by pq. -/
theorem odd_integral (hp : Odd p) (hq : Odd q) (hr : Rotating p q P Q)
    (h : Turn p q u v T) :
    turn p q P Q u v T =
      (∫ t in (0 : ℝ)..2 * π, L.integrand t) / (p * q : ℝ) := by
  rw [L.integral_substitution hp.pos hq.pos hr h, h.angle_odd hp hq]

theorem odd_integral_neg (hp : Odd p) (hq : Odd q) (hr : Rotating p q P Q)
    (h : Turn p q u v T) :
    turn p q P Q u v T < 0 ↔ (∫ t in (0 : ℝ)..2 * π, L.integrand t) < 0 := by
  have hp' := hp.pos
  have hq' := hq.pos
  rw [L.odd_integral hp hq hr h, div_lt_iff₀ (by positivity), zero_mul]

include L in
/-- With an even weight, the angle returns to zero and the two traversals
of the semicircle give cancelling contributions. -/
theorem even_integral (hp : 0 < p) (hq : 0 < q) (he : Even p ∨ Even q)
    (hr : Rotating p q P Q) (h : Turn p q u v T) : turn p q P Q u v T = 0 := by
  rw [L.integral_substitution hp hq hr h, h.angle_even hp hq he,
    intervalIntegral.integral_same, zero_div]

end Reduction

theorem even_turn_zero {δ : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (he : Even p ∨ Even q) (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) (h : Turn p q u v T) : turn p q P Q u v T = 0 := by
  obtain ⟨_, _, _, _, L, _⟩ := rotating_form hp hq hc hP hQ hr
  exact L.even_integral hp hq he hr h

end PlanarHgas.Quasi
