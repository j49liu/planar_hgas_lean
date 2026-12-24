import PlanarHgas.SturmInterval
import PlanarHgas.DenseInt
import PlanarHgas.AlgSum

/-! Validity tests for INTSIGN and the isolating-interval labels of ALGSUM.
These operate on signed integer coefficient lists after decoding. -/

namespace PlanarHgas
open Polynomial DenseRat Sturm Set

def asRat (a : List ℤ) : List ℚ := a.map (fun z : ℤ => (z:ℚ))

theorem cast_intPoly (a : List ℤ) : (intPoly a).map (algebraMap ℤ ℝ) = poly (asRat a) :=
  map_intPoly a

theorem deg_asRat (a : List ℤ) : deg (asRat a) = (intPoly a).natDegree := by
  rw [deg_eq,← cast_intPoly,natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective ℤ ℝ)]

theorem zero_asRat (a : List ℤ) : lc (asRat a) = 0 ↔ intPoly a = 0 := by
  rw [lc_eq_zero_iff,← cast_intPoly,Polynomial.map_eq_zero_iff
    (FaithfulSMul.algebraMap_injective ℤ ℝ)]

def validPair (a d : List ℤ) : Bool :=
  decide (lc (asRat a) = 0 ∨ deg (asRat a) + 2 ≤ deg (asRat d)) && rootFree (asRat d)

theorem validPair_spec (a d : List ℤ) :
    validPair a d = true ↔ (IntegralInput.mk (intPoly a) (intPoly d)).valid := by
  simp only [validPair,Bool.and_eq_true,decide_eq_true_eq,deg_asRat,zero_asRat,
    rootFree_spec,IntegralInput.valid,IntegralInput.den,cast_intPoly]

def validLabel (a : List ℤ) (l r : ℚ) : Bool :=
  let f := asRat a
  decide (l < r ∧ value f l ≠ 0 ∧ value f r ≠ 0 ∧ intervalCount f l r = 1)

theorem value_ne (a : List ℚ) (t : ℚ) : value a t ≠ 0 ↔ (poly a).eval (t : ℝ) ≠ 0 := by
  rw [← value_eq,Rat.cast_ne_zero]

theorem validLabel_spec (a : List ℤ) (l r : ℚ) :
    validLabel a l r = true ↔ ∃ x, (RootLabel.mk (intPoly a) l r).represents x := by
  simp only [validLabel,decide_eq_true_eq,value_ne,RootLabel.represents,cast_intPoly]
  constructor
  · rintro ⟨hlr,hl,hr,hc⟩
    have ha : poly (asRat a) ≠ 0 := fun hz => hl (by simp [hz])
    obtain ⟨x,⟨hx,he⟩,hu⟩ := (intervalCount_one ha hlr).mp hc
    exact ⟨x,hx,hl,hr,he,fun y hy h => hu y ⟨hy,h⟩⟩
  · rintro ⟨x,hx,hl,hr,he,hu⟩
    have ha : poly (asRat a) ≠ 0 := fun hz => hl (by simp [hz])
    have hlr : l < r := by exact_mod_cast hx.1.trans hx.2
    exact ⟨hlr,hl,hr,(intervalCount_one ha hlr).mpr ⟨x,⟨hx,he⟩,fun y hy => hu y hy.1 hy.2⟩⟩

end PlanarHgas
