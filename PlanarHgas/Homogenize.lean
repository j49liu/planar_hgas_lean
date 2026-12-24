import PlanarHgas.ChartPolynomial
import Mathlib.Analysis.Polynomial.Order

/-! Homogenizing a polynomial and recovering it from the chart x = 1. -/

namespace PlanarHgas

open Polynomial

noncomputable def homogenize (d : ℕ) (A : ℝ[X]) : ℝ → ℝ → ℝ :=
  dense d (fun i => A.coeff i.val)

theorem chartPoly_coeffs {d : ℕ} {A : ℝ[X]} (h : A.natDegree ≤ d) :
    chartPoly d (fun i => A.coeff i.val) = A := by
  rw [chartPoly, Fin.sum_univ_eq_sum_range (fun i => C (A.coeff i) * X ^ i)]
  exact (A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h)).symm

theorem homogenize_eval {d : ℕ} {A : ℝ[X]} (h : A.natDegree ≤ d) (t : ℝ) :
    homogenize d A 1 t = A.eval t := by
  rw [homogenize, ← chartPoly_eval, chartPoly_coeffs h]

theorem homogenize_top {D : ℝ[X]} (h : D ≠ 0) :
    homogenize D.natDegree D 0 1 ≠ 0 := by
  rw [homogenize, ← chartPoly_coeff_top, chartPoly_coeffs le_rfl]
  exact leadingCoeff_ne_zero.mpr h

/-- In the absence of real roots the signs at both ends must agree at zero. -/
theorem even_natDegree_of_no_real_roots {D : ℝ[X]} (h : ∀ t : ℝ, D.eval t ≠ 0) :
    Even D.natDegree := by
  rcases D.natDegree.even_or_odd with heven | hodd
  · exact heven
  have hleft : ∀ t : ℝ, D.IsRoot t → 0 < t := fun t ht => (h t ht).elim
  have hright : ∀ t : ℝ, D.IsRoot t → t < 0 := fun t ht => (h t ht).elim
  rcases le_total 0 D.leadingCoeff with hpos | hneg
  · have hl := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hleft hpos
    rw [Int.cast_negOnePow_natCast, hodd.neg_one_pow, neg_one_mul, neg_pos] at hl
    exact (hl.not_ge (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hright hpos).le).elim
  · have hl := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos hleft hneg
    rw [Int.cast_negOnePow_natCast, hodd.neg_one_pow, neg_one_mul, neg_neg_iff_pos] at hl
    exact (hl.not_ge (eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hright hneg).le).elim

end PlanarHgas
