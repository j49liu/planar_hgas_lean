import PlanarHgas.HermiteReduction
import PlanarHgas.Intsign
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Hermite reduction preserves the real-line integral. -/

namespace PlanarHgas.Hermite

open Polynomial MeasureTheory

variable {A D G B P R : ℝ[X]}

theorem Reduction.hasDerivAt (h : Reduction A D G B P R) {t : ℝ} (ht : D.eval t ≠ 0) :
    HasDerivAt (fun u => P.eval u / G.eval u)
      (A.eval t / D.eval t - R.eval t / B.eval t) t := by
  rw [h.eval_identity ht]
  rw [h.factor, eval_mul] at ht
  exact (P.hasDerivAt t).fun_div (G.hasDerivAt t) (left_ne_zero_of_mul ht)

/-- The original and reduced quotients are integrable. Their difference is
the derivative of P/G, whose limits at both ends are zero. -/
theorem Reduction.integral_eq (h : Reduction A D G B P R)
    (hgap : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hne : ∀ t : ℝ, D.eval t ≠ 0) :
    (∫ t : ℝ, A.eval t / D.eval t) = ∫ t : ℝ, R.eval t / B.eval t := by
  have hb (t : ℝ) : B.eval t ≠ 0 := by
    have ht := hne t
    rw [h.factor, eval_mul] at ht
    exact right_ne_zero_of_mul ht
  have hA := (intsign_field hgap hne).2.1
  have hR := (intsign_field (h.gap hgap) hb).2.1
  have eq := integral_of_hasDerivAt_of_tendsto (fun t => h.hasDerivAt (hne t))
    (hA.sub hR) (P.div_tendsto_atBot_zero_of_degree_lt G h.primitive)
    (P.div_tendsto_atTop_zero_of_degree_lt G h.primitive)
  rw [integral_sub hA hR, sub_zero, sub_eq_zero] at eq
  exact eq

end PlanarHgas.Hermite
