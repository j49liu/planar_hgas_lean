import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The change of variables in Lemma 4.1. -/

namespace PlanarHgas

open MeasureTheory Real Set

/-- For a continuous π-periodic integrand, one full turn is twice the integral
over the real line obtained by substituting θ = arctan t. -/
theorem integral_periodic_arctan {g : ℝ → ℝ} (hc : Continuous g)
    (hp : Function.Periodic g Real.pi) :
    Integrable (fun t : ℝ => g (arctan t) / (1 + t ^ 2)) ∧
    (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) =
      2 * ∫ t : ℝ, g (arctan t) / (1 + t ^ 2) := by
  -- The inverse tangent maps the real line onto the open half-turn.
  let J (t : ℝ) := (1 + t ^ 2)⁻¹
  have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt arctan (J t) univ t :=
    fun t _ => (hasDerivAt_arctan' t).hasDerivWithinAt
  have hm : MonotoneOn arctan univ := arctan_strictMono.monotone.monotoneOn _
  have hJ : (fun t => J t • g (arctan t)) = (fun t => g (arctan t) / (1 + t ^ 2)) := by
    funext t
    rw [smul_eq_mul, div_eq_inv_mul]
  constructor
  · have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      MeasurableSet.univ hd hm g
    rw [image_univ, range_arctan, hJ, integrableOn_univ] at hi
    exact hi.mp (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  · have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn
      MeasurableSet.univ hd hm g
    rw [image_univ, range_arctan, hJ, setIntegral_univ] at hsub
    -- Centre a period at zero. The two endpoints have measure zero.
    have hshift := hp.intervalIntegral_add_eq 0 (-(π / 2))
    rw [zero_add, show -(π / 2) + π = π / 2 by ring] at hshift
    have hle : -(π / 2) ≤ π / 2 := neg_le_self (half_pos pi_pos).le
    rw [two_mul π, hp.intervalIntegral_add_eq_add 0 π (fun a b => hc.intervalIntegrable a b),
      zero_add, ← two_mul, hshift, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, hsub]

end PlanarHgas
