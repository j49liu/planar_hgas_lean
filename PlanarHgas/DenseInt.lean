import PlanarHgas.DenseRat

/-! Integer input lists for the univariate tests and Newton circuit. -/

namespace PlanarHgas.DenseRat
open Polynomial

noncomputable def intPoly : List ℤ → ℤ[X]
  | [] => 0
  | z :: a => C z + X * intPoly a

theorem map_intPoly (a : List ℤ) :
    (intPoly a).map (algebraMap ℤ ℝ) = poly (a.map (fun z : ℤ => (z:ℚ))) := by
  induction a with
  | nil => simp [intPoly]
  | cons z a ih =>
    rw [intPoly, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, ih, List.map_cons, poly_cons]
    simp

theorem coeff_intPoly (a : List ℤ) (i : ℕ) :
    (intPoly a).coeff i = a[i]?.getD 0 := by
  induction a generalizing i with
  | nil => simp [intPoly]
  | cons z a ih =>
    cases i with
    | zero => simp [intPoly]
    | succ i => rw [intPoly,coeff_add,coeff_C,coeff_X_mul,ih]; simp

end PlanarHgas.DenseRat
