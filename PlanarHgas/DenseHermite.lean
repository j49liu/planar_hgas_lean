import PlanarHgas.DenseHermiteReduction
import PlanarHgas.ClearLists
import PlanarHgas.HermiteInteger

/-!
# Hermite reduction on integer coefficient lists

The algorithm uses rational elimination, then clears both lists with a common
positive multiplier. The specification relates the resulting integer input to
the original integral over the real line.
-/

namespace PlanarHgas.DenseRat

open Polynomial

/-- Reduce to a square-free denominator while preserving the integral.
The last Euclidean remainder can carry a large scalar. Multiplying both
polynomials by its leading coefficient cancels this scalar before clearing
the remaining rational denominators. -/
def hermite (a d : List ℤ) : List ℤ × List ℤ :=
  let A := asRat a
  let D := asRat d
  let G := gcd D (deriv D)
  let B := quot D G
  let c := lc G
  clearPair (scale c (reducedNum A G B)) (scale c B)

private theorem clear_separable {a b : List ℚ} (hb : (poly b).Separable) :
    ((pair (clearPair a b)).D.map (algebraMap ℤ ℂ)).Separable := by
  obtain ⟨c, hc, _, he⟩ := clearPair_eq a b
  have h : (pair (clearPair a b)).den.Separable := by
    rw [he]
    exact Polynomial.Separable.unit_mul (isUnit_C.mpr hc.ne'.isUnit) hb
  have hmap := (Polynomial.separable_map (algebraMap ℝ ℂ)).mpr h
  rw [IntegralInput.den, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hmap
  exact hmap

private theorem clear_degree (a b : List ℚ) :
    (pair (clearPair a b)).D.natDegree = (poly b).natDegree := by
  obtain ⟨c, hc, _, he⟩ := clearPair_eq a b
  rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)]
  change (pair (clearPair a b)).den.natDegree = _
  rw [he, natDegree_C_mul hc.ne']

/-- For every valid integer input, executable Hermite reduction preserves validity
and the real-line integral. It removes repeated complex roots without increasing
the degree of the denominator. -/
theorem hermite_spec (a d : List ℤ) (h : (pair (a,d)).valid) :
    let r := pair (hermite a d)
    r.valid ∧ r.value = (pair (a,d)).value ∧
      (r.D.map (algebraMap ℤ ℂ)).Separable ∧ r.D.natDegree ≤ (intPoly d).natDegree := by
  let A := asRat a
  let D := asRat d
  let G := gcd D (deriv D)
  let B := squarefreePart D
  let R := scale (lc G) (reducedNum A G B)
  let U := scale (lc G) B
  have ha : (pair (a,d)).num = poly A := cast_intPoly a
  have hd : (pair (a,d)).den = poly D := cast_intPoly d
  have hgap := IntegralInput.gap h
  rw [ha, hd] at hgap
  have hne : ∀ t : ℝ, (poly D).eval t ≠ 0 := by rw [← hd]; exact h.2
  have hd0 : poly D ≠ 0 := fun he => hne 0 (by simp [he])
  have hfac : poly D = poly G * poly B := by
    rw [show G = gcd D (deriv D) from rfl, poly_gcd, poly_deriv]
    exact (gcd_mul_squarefreePart D).symm
  have hc : (lc G : ℝ) ≠ 0 := by
    rw [lc_eq, leadingCoeff_ne_zero]
    exact left_ne_zero_of_mul (hfac ▸ hd0 : poly G * poly B ≠ 0)
  obtain ⟨P, hr₀⟩ := reducedNum_spec A D G B hd0 hgap hfac rfl
  have hr := hr₀.rescale hc
  rw [← poly_scale, ← poly_scale] at hr
  change (pair (clearPair R U)).valid ∧
    (pair (clearPair R U)).value = (pair (a,d)).value ∧
    ((pair (clearPair R U)).D.map (algebraMap ℤ ℂ)).Separable ∧
    (pair (clearPair R U)).D.natDegree ≤ (intPoly d).natDegree
  refine ⟨clearPair_valid (hr.gap hgap) ?_, ?_, clear_separable hr.separable, ?_⟩
  · intro t
    have ht := hne t
    rw [hr.factor, eval_mul] at ht
    exact right_ne_zero_of_mul ht
  · rw [clearPair_value, IntegralInput.value, ha, hd]
    exact (hr.integral_eq hgap hne).symm
  · rw [clear_degree, poly_scale, natDegree_C_mul hc, ← deg_asRat, deg_eq]
    exact natDegree_squarefreePart_le D

end PlanarHgas.DenseRat
