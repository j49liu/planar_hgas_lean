import PlanarHgas.RationalIntegral
import PlanarHgas.Intsign

/-! From a signed sum of square roots to the rotating field of Theorem 7.6. -/

namespace PlanarHgas

open Polynomial

noncomputable section

variable {ι : Type*} (s : Finset ι)

section Denominator

variable (a : ι → ℝ)

private def ssrProduct : ℝ[X] :=
  ∏ i ∈ s, (C (a i) + X ^ 2)

def ssrDenominatorPoly : ℝ[X] := (1 + X ^ 2) * ssrProduct s a

theorem ssrDenominatorPoly_eval (t : ℝ) :
    (ssrDenominatorPoly s a).eval t = ssrDenominator s a t := by
  simp [ssrDenominatorPoly, ssrProduct, ssrDenominator, eval_prod]

theorem ssrDenominatorPoly_ne_zero (ha : ∀ i ∈ s, 0 < a i) (t : ℝ) :
    (ssrDenominatorPoly s a).eval t ≠ 0 := by
  rw [ssrDenominatorPoly_eval]
  exact (ssrDenominator_pos s a ha t).ne'

private theorem quadratic_degree (r : ℝ) : (C r + X ^ 2).natDegree = 2 := by
  rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
  simp

private theorem quadratic_ne (r : ℝ) : C r + X ^ 2 ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [quadratic_degree]; decide)

private theorem product_degree : (ssrProduct s a).natDegree = 2 * s.card := by
  rw [ssrProduct, natDegree_prod _ _ (fun i _ => quadratic_ne (a i))]
  simp [Nat.mul_comm]

theorem ssrDenominatorPoly_degree : (ssrDenominatorPoly s a).natDegree = 2 * s.card + 2 := by
  have hprod : ssrProduct s a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => quadratic_ne (a i))
  have hq : (1 + X ^ 2 : ℝ[X]) ≠ 0 := by simpa using quadratic_ne 1
  have hdeg : (1 + X ^ 2 : ℝ[X]).natDegree = 2 := by simpa using quadratic_degree 1
  rw [ssrDenominatorPoly, natDegree_mul hq hprod, hdeg, product_degree, Nat.add_comm]

end Denominator

variable [DecidableEq ι] (b : ℝ) (c : ι → ℝ)
variable (a : ι → ℝ)

/-- Keeping the factor 1 + X² inside the sum gives the same degree bound
even when the index set is empty. -/
def ssrNumeratorPoly : ℝ[X] :=
  -(C b * ssrProduct s a +
    ∑ i ∈ s, (1 + X ^ 2) * (C (c i * a i) * ssrProduct (s.erase i) a))

theorem ssrNumeratorPoly_eval (t : ℝ) :
    (ssrNumeratorPoly s b c a).eval t = ssrNumerator s b c a t := by
  simp [ssrNumeratorPoly, ssrProduct, ssrNumerator, eval_prod, eval_finsetSum, Finset.mul_sum]

theorem ssrNumeratorPoly_degree : (ssrNumeratorPoly s b c a).natDegree ≤ 2 * s.card := by
  rw [ssrNumeratorPoly, natDegree_neg]
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (product_degree s a).le
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have hdeg : (1 + X ^ 2 : ℝ[X]).natDegree = 2 := by simpa using quadratic_degree 1
    have hc := (natDegree_C_mul_le (c i * a i) (ssrProduct (s.erase i) a)).trans
      (product_degree (s.erase i) a).le
    have hcard := Finset.card_erase_add_one hi
    exact natDegree_mul_le.trans (by omega)

theorem ssr_degree_gap :
    (ssrNumeratorPoly s b c a).natDegree + 2 ≤ (ssrDenominatorPoly s a).natDegree := by
  rw [ssrDenominatorPoly_degree]
  exact Nat.add_le_add_right (ssrNumeratorPoly_degree s b c a) 2

/-- The construction gives a proper rational function with no real poles. -/
theorem ssr_polynomials (ha : ∀ i ∈ s, 0 < a i) :
    ∃ A D : ℝ[X], A.natDegree + 2 ≤ D.natDegree ∧ (∀ t, D.eval t ≠ 0) ∧
      (∀ t, A.eval t = ssrNumerator s b c a t) ∧ (∀ t, D.eval t = ssrDenominator s a t) :=
  ⟨ssrNumeratorPoly s b c a, ssrDenominatorPoly s a, ssr_degree_gap s b c a,
    ssrDenominatorPoly_ne_zero s a ha, ssrNumeratorPoly_eval s b c a,
    ssrDenominatorPoly_eval s a⟩

/-- The explicit rotating field is GAS exactly for a strictly negative signed sum.
Repeated radicands, the empty sum and a zero numerator are all allowed. -/
theorem ssr_gas (ha : ∀ i ∈ s, 0 < a i) :
    let A := ssrNumeratorPoly s b c a
    let D := ssrDenominatorPoly s a
    let U := numeratorForm A D
    let V := homogenize D.natDegree D
    GAS (field (spinX U V) (spinY U V)) ↔ b + ∑ i ∈ s, c i * Real.sqrt (a i) < 0 := by
  have hgas := (intsign_field (Or.inr (ssr_degree_gap s b c a))
    (ssrDenominatorPoly_ne_zero s a ha)).2.2.2
  apply hgas.trans
  simp only [ssrNumeratorPoly_eval, ssrDenominatorPoly_eval]
  exact (ssr_integral_sign s b c a ha).2

end

end PlanarHgas
