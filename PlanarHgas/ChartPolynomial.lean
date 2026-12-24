import PlanarHgas.Dense
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Evaluation and degree bounds in the tangent chart of Lemma 4.1. -/

namespace PlanarHgas

open Polynomial

noncomputable section

variable (d : ℕ) (a b : Fin (d + 1) → ℝ)

/-- Restriction of a dense homogeneous component to the line x = 1. -/
def chartPoly : ℝ[X] := ∑ i, C (a i) * X ^ i.val

def polyA : ℝ[X] := chartPoly d a + X * chartPoly d b

def polyB : ℝ[X] := chartPoly d b - X * chartPoly d a

def polyD : ℝ[X] := (1 + X ^ 2) * polyB d a b

theorem chartPoly_eval (t : ℝ) : (chartPoly d a).eval t = dense d a 1 t := by
  simp [chartPoly, dense, eval_finsetSum]

theorem polyA_eval (t : ℝ) :
    (polyA d a b).eval t = dense d a 1 t + t * dense d b 1 t := by
  rw [polyA, eval_add, eval_mul, eval_X, chartPoly_eval, chartPoly_eval]

theorem polyB_eval (t : ℝ) :
    (polyB d a b).eval t = dense d b 1 t - t * dense d a 1 t := by
  rw [polyB, eval_sub, eval_mul, eval_X, chartPoly_eval, chartPoly_eval]

theorem polyD_eval (t : ℝ) :
    (polyD d a b).eval t = (1 + t ^ 2) * (dense d b 1 t - t * dense d a 1 t) := by
  rw [polyD, eval_mul, eval_add, eval_one, eval_pow, eval_X, polyB_eval]

theorem chartPoly_natDegree_le : (chartPoly d a).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

private theorem shifted_degree_le : (X * chartPoly d a).natDegree ≤ d + 1 := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X, Nat.add_comm]
  exact Nat.add_le_add_right (chartPoly_natDegree_le d a) 1

theorem polyA_natDegree_le : (polyA d a b).natDegree ≤ d + 1 :=
  natDegree_add_le_of_degree_le ((chartPoly_natDegree_le d a).trans (Nat.le_succ d))
    (shifted_degree_le d b)

/-- At the vertical direction only the pure y term survives. -/
theorem chartPoly_coeff_top : (chartPoly d a).coeff d = dense d a 0 1 := by
  rw [chartPoly, finsetSum_coeff, dense]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul_X_pow, one_pow, mul_one]
  by_cases hi : d = i.val
  · simp [hi]
  · have hpos : d - i.val ≠ 0 := by omega
    rw [if_neg hi, zero_pow hpos, mul_zero]

theorem polyB_coeff_top : (polyB d a b).coeff (d + 1) = -dense d a 0 1 := by
  have hlt : (chartPoly d b).natDegree < d + 1 :=
    Nat.lt_succ_of_le (chartPoly_natDegree_le d b)
  rw [polyB, coeff_sub, coeff_X_mul, coeff_eq_zero_of_natDegree_lt hlt,
    zero_sub, chartPoly_coeff_top]

theorem polyB_natDegree (ha : dense d a 0 1 ≠ 0) : (polyB d a b).natDegree = d + 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_sub_le _ _).trans (max_le
      ((chartPoly_natDegree_le d b).trans (Nat.le_succ d)) (shifted_degree_le d a))
  · rw [polyB_coeff_top]
    exact neg_ne_zero.mpr ha

theorem polyD_natDegree (ha : dense d a 0 1 ≠ 0) : (polyD d a b).natDegree = d + 3 := by
  have hq : (1 + X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_one, natDegree_X_pow]
    decide
  have hb := polyB_natDegree d a b ha
  have hq0 : (1 + X ^ 2 : ℝ[X]) ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [hq]; decide)
  have hb0 : polyB d a b ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [hb]; omega)
  rw [polyD, natDegree_mul hq0 hb0, hq, hb]
  omega

end

end PlanarHgas
