import PlanarHgas.TraceTest
import PlanarHgas.InputChecks

/-!
# Reading the normalized trace from an integer relation

A nonzero relation of minimal degree differs from the monic minimal
polynomial by its leading coefficient. Dividing by that coefficient
recovers the normalized trace directly from the two highest slots.
-/

namespace PlanarHgas.TraceTest

open Polynomial DenseRat

variable {d : ℕ}

theorem ofFn_coeff (c : Fin (d+1) → ℤ) (i : Fin (d+1)) :
    (intPoly (List.ofFn c)).coeff i.val = c i := by
  rw [coeff_intPoly, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
    Option.getD_some, List.getElem_ofFn]

theorem ofFn_degree (c : Fin (d+1) → ℤ) : (intPoly (List.ofFn c)).natDegree ≤ d := by
  rw [natDegree_le_iff_degree_le, degree_le_iff_coeff_zero]
  intro i hi
  rw [Nat.cast_lt] at hi
  rw [coeff_intPoly, List.getElem?_eq_none (by rw [List.length_ofFn]; exact hi)]
  rfl

theorem ofFn_ne {c : Fin (d+1) → ℤ} (hc : c ≠ 0) : intPoly (List.ofFn c) ≠ 0 := by
  intro he
  apply hc
  funext i
  rw [← ofFn_coeff c i, he, coeff_zero]
  rfl

theorem ofFn_bound {c : Fin (d+1) → ℤ} {t : ℕ} (hc : ∀ i, |c i| ≤ (2 : ℤ)^t) :
    ∀ i, |(intPoly (List.ofFn c)).coeff i| ≤ (2 : ℤ)^t := by
  intro i
  by_cases hi : i < d+1
  · exact (ofFn_coeff c ⟨i,hi⟩).symm ▸ hc ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((ofFn_degree c).trans_lt (by omega)), abs_zero]
    positivity

theorem ofFn_intPoly (G : ℤ[X]) {d : ℕ} (hd : G.natDegree ≤ d) :
    intPoly (List.ofFn (fun i : Fin (d+1) => G.coeff i.val)) = G := by
  ext i
  by_cases hi : i < d+1
  · exact ofFn_coeff _ ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((ofFn_degree _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]

/-- The mean of the roots, counting multiplicities. By convention, the
empty list and constant polynomials give zero. -/
def listMean (a : List ℤ) : ℚ :=
  let n := deg (asRat a)
  (-(a[n-1]?.getD 0 : ℚ)) / ((a[n]?.getD 0 : ℚ) * n)

theorem listMean_eq (a : List ℤ) :
    let p := (intPoly a).map (algebraMap ℤ ℚ)
    listMean a = -p.nextCoeff / (p.leadingCoeff * p.natDegree) := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℚ
  dsimp only [listMean]
  rw [deg_asRat, natDegree_map_eq_of_injective hi, nextCoeff_map hi,
    leadingCoeff_map_of_injective hi]
  by_cases h : (intPoly a).natDegree = 0
  · simp [h]
  · rw [nextCoeff_of_natDegree_pos (Nat.pos_of_ne_zero h), leadingCoeff,
      coeff_intPoly, coeff_intPoly]
    rfl

/-- A nonzero relation whose degree does not exceed the minimal degree
yields exactly the mean used in the trace test. -/
theorem listMean_spec {a : List ℤ} {x : ℝ} (ha : intPoly a ≠ 0) (hx : IsAlgebraic ℚ x)
    (he : ((intPoly a).map (algebraMap ℤ ℝ)).eval x = 0)
    (hn : (intPoly a).natDegree ≤ (minpoly ℚ x).natDegree) :
    listMean a = mean (minpoly ℚ x) := by
  let p := (intPoly a).map (algebraMap ℤ ℚ)
  have hi := FaithfulSMul.algebraMap_injective ℤ ℚ
  have hp : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr ((Polynomial.map_ne_zero_iff hi).mpr ha)
  have hd : minpoly ℚ x ∣ p := by
    apply minpoly.dvd
    rw [← eval_map_algebraMap, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact he
  have hg : p.natDegree ≤ (minpoly ℚ x).natDegree := by
    rwa [natDegree_map_eq_of_injective hi]
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic hx.isIntegral) hd hg
  rw [listMean_eq, mean]
  change -p.nextCoeff / (p.leadingCoeff * p.natDegree) = _
  rw [h, nextCoeff_C_mul, leadingCoeff_mul, leadingCoeff_C,
    (minpoly.monic hx.isIntegral).leadingCoeff, mul_one, natDegree_C_mul hp,
    ← mul_neg, mul_div_mul_left _ _ hp]

end PlanarHgas.TraceTest
