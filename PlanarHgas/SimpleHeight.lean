import PlanarHgas.SelectDisk
import PlanarHgas.ClearHeight
import PlanarHgas.FactorHeightSquarefree

/-!
# Height of the executable square-free part

Monic normalization removes the scalar introduced by polynomial division.
The leading coefficient of a primitive integral factor then clears every
coefficient denominator. We account for the actual product used by `clear`.
-/

namespace PlanarHgas.DenseRat

open Polynomial Slp.Emit FactorHeight

private theorem trim_nonempty_length (a : List ℚ) (ha : trim a ≠ []) :
    poly a ≠ 0 ∧ (trim a).length = (poly a).natDegree + 1 := by
  induction a with
  | nil => exact (ha rfl).elim
  | cons x a ih =>
    cases he : trim a with
    | nil =>
      have hp : poly a = 0 := by rw [← poly_trim a, he, poly_nil]
      have hx : x ≠ 0 := by intro h; exact ha (by simp [trim, he, h])
      simp [trim, he, hx, poly_cons, hp]
    | cons y b =>
      obtain ⟨hp, hl⟩ := ih (by simp [he])
      have hlt : (C (x : ℝ)).natDegree < (X * poly a).natDegree := by
        rw [natDegree_C, natDegree_X_mul hp]
        omega
      have hn := natDegree_add_eq_right_of_natDegree_lt hlt
      rw [natDegree_X_mul hp] at hn
      rw [poly_cons]
      refine ⟨fun h => ?_, ?_⟩
      · rw [h, natDegree_zero] at hn
        omega
      · rw [he] at hl
        simp only [trim, he, hn, List.length_cons] at hl ⊢
        omega

theorem trim_length_le (a : List ℚ) : (trim a).length ≤ (poly a).natDegree + 1 := by
  by_cases he : trim a = []
  · simp [he]
  exact (trim_nonempty_length a he).2.le

theorem simpleList_length (a : List ℤ) : (simpleList a).length ≤ (intPoly a).natDegree + 1 := by
  let b := squarefreePart (asRat a)
  let q := if lc b = 0 then (1 : ℚ) else (lc b)⁻¹
  rw [simpleList, clear, List.length_map]
  apply (trim_length_le (scale q b)).trans
  rw [poly_scale]
  have he : (poly (asRat a)).natDegree = (intPoly a).natDegree := by
    rw [← deg_eq, deg_asRat]
  exact Nat.add_le_add_right ((natDegree_C_mul_le _ _).trans
    ((natDegree_squarefreePart_le _).trans_eq he)) _

theorem simpleList_degree (a : List ℤ) :
    (intPoly (simpleList a)).natDegree ≤ (intPoly a).natDegree := by
  apply natDegree_le_of_degree_le
  rw [degree_le_iff_coeff_zero]
  intro j hj
  rw [Nat.cast_lt] at hj
  rw [coeff_intPoly, List.getElem?_eq_none ((simpleList_length a).trans hj)]
  rfl

theorem listBits_le_length_mul (a : List ℤ) :
    listBits a ≤ a.length * (bits a + 1) := by
  induction a with
  | nil => simp [listBits]
  | cons z a ih =>
    rw [listBits, List.length_cons, Nat.succ_mul, bits, add_comm _ (listBits a)]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)

theorem simpleMonic_identity {a : List ℤ} (ha : intPoly a ≠ 0) {B : ℤ[X]}
    (h : SquarefreePart (intPoly a) B) :
    C (B.leadingCoeff : ℝ) * poly (simpleMonic a) = B.map (algebraMap ℤ ℝ) := by
  let b := squarefreePart (asRat a)
  let F := B.map (algebraMap ℤ ℝ)
  have hd : poly (asRat a) ≠ 0 := by
    rw [← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr ha
  have hb : poly b ≠ 0 := (squarefreePart_eq_zero_iff _).not.mpr hd
  have hdiv : F ∣ poly b := by
    obtain ⟨k, hk⟩ := squarefreePart_cover hd
    apply (h.separable_map ℝ).squarefree.isRadical k
    apply Dvd.dvd.trans _ hk
    rw [← cast_intPoly]
    exact Polynomial.map_dvd _ h.divides
  have hrev : poly b ∣ F := by
    obtain ⟨k, hk⟩ := h.cover
    have hv := Polynomial.map_dvd (algebraMap ℚ ℝ) hk
    rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map,
      ← IsScalarTower.algebraMap_eq, cast_intPoly] at hv
    exact (squarefree_squarefreePart hd).isRadical k _ ((squarefreePart_dvd _).trans hv)
  obtain ⟨u, hu⟩ := dvd_dvd_iff_associated.mp ⟨hrev, hdiv⟩
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hc, mul_comm] at hu
  have hl : (B.leadingCoeff : ℝ) = c * (poly b).leadingCoeff := by
    have he := congrArg leadingCoeff hu
    rw [leadingCoeff_mul, leadingCoeff_C, show F = _ from rfl,
      leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)] at he
    exact he.symm
  have hn := (lc_ne_zero_iff b).mpr hb
  change C (B.leadingCoeff : ℝ) * poly (trim (scale (if lc b = 0 then 1 else (lc b)⁻¹) b)) = F
  rw [poly_trim, if_neg hn, poly_scale, Rat.cast_inv, lc_eq, hl, ← mul_assoc, ← map_mul,
    mul_inv_cancel_right₀ (leadingCoeff_ne_zero.mpr hb), hu]

def simpleBits (n τ : ℕ) :=
  let t := τ + 2 * n
  t + (n + 1) * t + 1

theorem simpleBits_mono {m n t u : ℕ} (hm : m ≤ n) (ht : t ≤ u) :
    simpleBits m t ≤ simpleBits n u := by unfold simpleBits; dsimp only; gcongr

theorem simpleList_bits {a : List ℤ} {τ : ℕ} (ha : intPoly a ≠ 0)
    (hc : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ) :
    bits (simpleList a) ≤ simpleBits (intPoly a).natDegree τ := by
  obtain ⟨B, h⟩ := exists_squarefree_part ha
  have hb := h.coeff_bits ha hc
  have hn : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_dvd_ne_zero ha h.divides)
  have hs := slotBounds_of_scaled hn (hb B.natDegree)
    (by simp : |(1 : ℤ)| ≤ (2 : ℤ)^0) hb (Nat.lt_succ_of_le (h.degree_le ha))
    (xs := simpleMonic a) (by simpa using simpleMonic_identity ha h)
  simpa only [simpleList, simpleBits, zero_add] using hs.clear_bits hs.common_le

end PlanarHgas.DenseRat
