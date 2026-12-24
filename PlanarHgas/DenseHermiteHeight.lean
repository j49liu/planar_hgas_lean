import PlanarHgas.ClearHeight
import PlanarHgas.HermiteUnique
import PlanarHgas.FactorHeightInput

/-! Heights for the executable Hermite reduction. Its final scaling gives
the same leading coefficient as the original denominator. This fixes the
scalar in the uniqueness theorem and bounds each reduced rational slot. -/

namespace PlanarHgas.DenseRat

open Polynomial Slp.Emit FactorHeight

local notation "ℝ₀" => algebraMap ℤ ℝ

/-- Each list uses at most n+1 nonzero slots. The product used by
`clearPair` contains at most 2(n+1) nontrivial denominators. -/
def hermiteBits (n τ : ℕ) :=
  let t := reducedBits n τ
  τ + t + 2*((n + 1)*t) + 1

theorem hermiteBits_mono {m n u v : ℕ} (hm : m ≤ n) (hu : u ≤ v) :
    hermiteBits m u ≤ hermiteBits n v := by
  unfold hermiteBits reducedBits minorBits entryBits
  dsimp only
  gcongr

private theorem clear_normalized {A D : ℤ[X]} {a b : List ℚ} {G P : ℝ[X]} {τ : ℕ}
    (hd : D ≠ 0) (ha : A.degree < D.degree)
    (ca : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ) (cd : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ)
    (h : Hermite.Reduction (A.map ℝ₀) (D.map ℝ₀) G (poly b) P (poly a))
    (hl : (poly b).leadingCoeff = (D.map ℝ₀).leadingCoeff) :
    bits (clearPair a b).1 ≤ hermiteBits D.natDegree τ ∧
    bits (clearPair a b).2 ≤ hermiteBits D.natDegree τ := by
  obtain ⟨U,V,g,p,hr,cu,cv⟩ := reduce_integer_bits hd ha ca cd
  have h' := hr.extend ℝ
  have hi := FaithfulSMul.algebraMap_injective ℤ ℝ
  have hd' := (Polynomial.map_ne_zero_iff hi).mpr hd
  obtain ⟨hB, hA⟩ := h.proportional hd' h'
  rw [hl, leadingCoeff_map_of_injective hi, leadingCoeff_map_of_injective hi] at hB hA
  have hv := (Polynomial.map_ne_zero_iff hi).mp h'.separable.ne_zero
  have hc := leadingCoeff_ne_zero.mpr hv
  have dv : V.natDegree ≤ D.natDegree := by
    have hdvd : V.map ℝ₀ ∣ D.map ℝ₀ := by rw [h'.factor]; exact dvd_mul_left _ _
    simpa only [natDegree_map_eq_of_injective hi] using natDegree_le_of_dvd hdvd hd'
  have du : U.natDegree ≤ V.natDegree := by
    simpa only [natDegree_map_eq_of_injective hi] using natDegree_le_natDegree h'.proper.le
  exact clearPair_bits
    (slotBounds_of_scaled hc (cv V.natDegree) (cd D.natDegree) cu
      (Nat.lt_succ_of_le (du.trans dv)) hA)
    (slotBounds_of_scaled hc (cv V.natDegree) (cd D.natDegree) cv
      (Nat.lt_succ_of_le dv) hB)

/-- Bit bounds on the exact output of `hermite`, including the product of
coefficient denominators used by the executable implementation. -/
theorem hermite_bits {a d : List ℤ} {τ : ℕ} (hv : (pair (a,d)).valid)
    (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ)
    (cd : ∀ i, |(intPoly d).coeff i| ≤ (2 : ℤ)^τ) :
    bits (hermite a d).1 ≤ hermiteBits (intPoly d).natDegree τ ∧
    bits (hermite a d).2 ≤ hermiteBits (intPoly d).natDegree τ := by
  let A := asRat a
  let D := asRat d
  let G := gcd D (deriv D)
  let B := squarefreePart D
  have hd : intPoly d ≠ 0 := by
    intro he
    have hne := hv.2 0
    change ((intPoly d).map ℝ₀).eval 0 ≠ 0 at hne
    exact hne (by simp [he])
  have ha : (intPoly a).degree < (intPoly d).degree := by
    have hgap : intPoly a = 0 ∨ (intPoly a).natDegree + 2 ≤ (intPoly d).natDegree := hv.1
    rcases hgap with h | h
    · rw [h, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hd)
    · exact degree_lt_degree (by omega)
  have hd' : poly D ≠ 0 := by
    rw [show D = asRat d from rfl, ← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr hd
  have hgap : poly A = 0 ∨ (poly A).natDegree + 2 ≤ (poly D).natDegree := by
    unfold A D
    rw [← cast_intPoly, ← cast_intPoly]
    exact IntegralInput.gap hv
  have hfac : poly D = poly G * poly B := by
    rw [show G = gcd D (deriv D) from rfl, poly_gcd, poly_deriv]
    exact (gcd_mul_squarefreePart D).symm
  have hc : (lc G : ℝ) ≠ 0 := by
    rw [lc_eq, leadingCoeff_ne_zero]
    exact left_ne_zero_of_mul (hfac ▸ hd' : poly G * poly B ≠ 0)
  obtain ⟨p, hr⟩ := reducedNum_spec A D G B hd' hgap hfac rfl
  have h := hr.rescale hc
  rw [← poly_scale, ← poly_scale, ← cast_intPoly a, ← cast_intPoly d] at h
  apply clear_normalized hd ha ca cd h
  rw [poly_scale, leadingCoeff_mul, leadingCoeff_C, lc_eq, cast_intPoly d,
    show asRat d = D from rfl, hfac, leadingCoeff_mul]

end PlanarHgas.DenseRat
