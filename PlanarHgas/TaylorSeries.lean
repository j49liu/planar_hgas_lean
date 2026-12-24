import PlanarHgas.TaylorTest
import PlanarHgas.TaylorPoint
import PlanarHgas.DenseHermiteLinear
import PlanarHgas.InputChecks

/-! Computing the Taylor test using rational arithmetic only. -/
namespace PlanarHgas.Subdivision
open Polynomial DenseRat

abbrev Series := List ℚ × List ℚ

def shiftStep (c : Point) (a : ℚ) (b : Series) : Series :=
  (add (a :: b.1) (DenseRat.sub (scale c.1 b.1) (scale c.2 b.2)),
   add (0 :: b.2) (add (scale c.2 b.1) (scale c.1 b.2)))

def expansion (c : Point) : List ℚ → Series
  | [] => ([],[])
  | a :: xs => shiftStep c a (expansion c xs)

noncomputable def expandPoly (b : Series) : ℂ[X] :=
  (poly b.1).map (algebraMap ℝ ℂ) + C Complex.I * (poly b.2).map (algebraMap ℝ ℂ)

private theorem shiftStep_eq (c : Point) (a : ℚ) (b : Series) :
    expandPoly (shiftStep c a b) = C (a:ℂ) + (X + C (embed c)) * expandPoly b := by
  simp only [expandPoly,shiftStep,poly_add,poly_sub,poly_cons,poly_scale,
    Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    map_ratCast,embed_eq,map_add,map_mul,Rat.cast_zero,map_zero,Polynomial.map_zero]
  have hi : C Complex.I ^ 2 = (-1:ℂ[X]) := by rw [← map_pow, Complex.I_sq,map_neg,map_one]
  linear_combination -C (c.2:ℂ) * (poly b.2).map (algebraMap ℝ ℂ) * hi

theorem expansion_eq (c : Point) (a : List ℚ) :
    expandPoly (expansion c a) = taylor (embed c) ((poly a).map (algebraMap ℝ ℂ)) := by
  induction a with
  | nil => simp [expansion,expandPoly]
  | cons x a ih =>
    rw [expansion,shiftStep_eq,ih,poly_cons,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_mul,Polynomial.map_X,map_ratCast (algebraMap ℝ ℂ),map_add,taylor_C,taylor_mul,taylor_X]

def term (b : Series) (i : ℕ) : Point := (b.1[i]?.getD 0,b.2[i]?.getD 0)

theorem term_eq (b : Series) (i : ℕ) : embed (term b i) = (expandPoly b).coeff i := by
  rw [expandPoly,coeff_add,coeff_C_mul,coeff_map,coeff_map,coeff_poly,coeff_poly,
    map_ratCast,map_ratCast,embed_eq,term,mul_comm]


def keep (a : List ℤ) (c : Point) (r : ℚ) : Bool :=
  let b := expansion c (asRat a)
  let n := deg (asRat a)
  (List.range n).any fun i =>
    decide (norm2 (term b 0) ≤ (n:ℚ)^2 * (norm2 (term b (i+1)) * ((2*r)^(i+1))^2))

private theorem compare_term (b : Series) (n i : ℕ) {r : ℚ} (hr : 0 < r) :
    norm2 (term b 0) ≤ (n:ℚ)^2 * (norm2 (term b (i+1)) * ((2*r)^(i+1))^2) ↔
    ‖(expandPoly b).coeff 0‖ ≤ (n:ℝ) * (‖(expandPoly b).coeff (i+1)‖ * (2*(r:ℝ))^(i+1)) := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [norm2_eq,norm2_eq,term_eq,term_eq,← mul_pow,← mul_pow]
  exact sq_le_sq₀ (norm_nonneg _) (by positivity)

theorem keep_spec (a : List ℤ) (c : Point) {r : ℚ} (hr : 0 < r) :
    keep a c r = true ↔ Test (taylor (embed c) ((intPoly a).map (algebraMap ℤ ℂ))) (2*r) := by
  simp only [keep,List.any_eq_true,List.mem_range,decide_eq_true_eq,compare_term _ _ _ hr,
    expansion_eq,← cast_intPoly,Polynomial.map_map,← IsScalarTower.algebraMap_eq,Test,
    natDegree_taylor,deg_asRat,natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective ℤ ℂ)]

end PlanarHgas.Subdivision
