import PlanarHgas.DenseResiduePowers
import PlanarHgas.DenseDifferences
import PlanarHgas.ResiduePolynomial

/-!
# An integer polynomial for all imaginary parts of the residues

The executable construction uses rational power sums and Newton's identities.
After clearing denominators it equals a positive multiple of the product
over all ordered pairs of poles. No ordering or approximation of the poles
enters the computation.
-/

namespace PlanarHgas.DenseRat

open Polynomial Newton

/-- Compute the requested power sums once and reuse them. -/
def lookupPower (a : List ℚ) (p : ℕ → ℚ) (k : ℕ) : ℚ :=
  match a[k]? with
  | some q => q
  | none => p k

theorem lookupPower_eq (p : ℕ → ℚ) (n : ℕ) :
    lookupPower ((List.range (n + 1)).map p) p = p := by
  funext k
  by_cases h : k < n + 1
  · simp [lookupPower, List.getElem?_range h]
  · have hn : (List.range (n + 1))[k]? = none := List.getElem?_eq_none (by simp; omega)
    simp [lookupPower, hn]

/-- Monic rational polynomial for the differences divided by `2i`. -/
def residueMonic (a d : List ℤ) : List ℚ :=
  let n := (deg (asRat d)) ^ 2
  let p := residueRep (asRat a) (asRat d)
  let f := residuePower (asRat d) p
  let r := (List.range (n + 1)).map f
  let g := differencePower (lookupPower r f)
  let s := (List.range (n + 1)).map g
  vietaList (lookupPower s g) n

/-- An integer polynomial of degree `(deg d)²` for a separable denominator. -/
def residueList (a d : List ℤ) : List ℤ :=
  let b := residueMonic a d
  clear (common b) b

theorem residueList_length (a d : List ℤ) :
    (residueList a d).length = (intPoly d).natDegree ^ 2 + 1 := by
  simp only [residueList, clear, List.length_map, residueMonic, vietaList_length, deg_asRat]

theorem residueMonic_spec (a d : List ℤ)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) :
    (poly (residueMonic a d)).map (algebraMap ℝ ℂ) = differences (intPoly a) (intPoly d) := by
  simp only [residueMonic, lookupPower_eq]
  exact vietaList_differences (poles (intPoly d)) (residue (intPoly a) (intPoly d)) _ _
    (by rw [poles_card hs, deg_asRat]) (fun k _ => residuePower_spec a d hs k)

theorem residueList_map (a d : List ℤ)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) :
    (intPoly (residueList a d)).map (algebraMap ℤ ℂ) =
      C (common (residueMonic a d) : ℂ) * differences (intPoly a) (intPoly d) := by
  rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ, ← Polynomial.map_map, residueList,
    clear_eq _ (fun _ hx => dvd_common hx), Polynomial.map_mul, Polynomial.map_C,
    residueMonic_spec a d hs, map_natCast]

/-- Repeated residues and removable poles are allowed. Every imaginary
part is a root, and the polynomial has exactly the advertised degree. -/
theorem residueList_spec (a d : List ℤ)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) :
    intPoly (residueList a d) ≠ 0 ∧
    (intPoly (residueList a d)).natDegree = (intPoly d).natDegree ^ 2 ∧
    ∀ z ∈ poles (intPoly d), ((intPoly (residueList a d)).map (algebraMap ℤ ℂ)).eval
      ((residue (intPoly a) (intPoly d) z).im : ℂ) = 0 := by
  have hd : intPoly d ≠ 0 := fun h => hs.ne_zero (by rw [h, Polynomial.map_zero])
  have hc : (common (residueMonic a d) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (common_pos _).ne'
  have hm : (differences (intPoly a) (intPoly d)).Monic := by
    apply monic_prod_of_monic
    intro z _
    apply monic_prod_of_monic
    exact fun w _ => monic_X_sub_C _
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · intro h
    have hne := mul_ne_zero (C_ne_zero.mpr hc) hm.ne_zero
    apply hne
    rw [← residueList_map a d hs, h, Polynomial.map_zero]
  · rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ),
      residueList_map a d hs, natDegree_C_mul hc, differences_degree, poles_card hs]
  · rw [residueList_map a d hs, eval_mul, differences_root _ hd hz, mul_zero]

end PlanarHgas.DenseRat
