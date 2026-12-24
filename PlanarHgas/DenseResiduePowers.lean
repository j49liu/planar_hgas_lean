import PlanarHgas.ClearLists
import PlanarHgas.DenseHermiteLinear
import PlanarHgas.QuotientResidue
import PlanarHgas.ConvergencePolynomial

/-!
# Power sums of residues

Solve the congruence `P D' ≡ A mod D` by rational elimination. Then
`P(z) = A(z) / D'(z)` at every root of a separable denominator. Applying
the remainder functional to `D' P^k` gives the power sum of order `k`.
-/

namespace PlanarHgas.DenseRat

open Polynomial Newton

private noncomputable def derivativeMul (D : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := (P * D.derivative) % D
  map_add' P Q := by simp only [add_mul, Polynomial.add_mod]
  map_smul' t P := by
    simp only [smul_mul_assoc, Polynomial.mod_def, smul_modByMonic, RingHom.id_apply]

/-- Representative of the residue function in the quotient by `d`. -/
def residueRep (a d : List ℚ) : List ℚ :=
  linearSolve (deg d) (fun p => rem (mul p (deriv d)) d) (rem a d)

private theorem residueRep_mod (a d : List ℚ) (hs : (poly d).Separable) :
    (poly (residueRep a d) * (poly d).derivative) % poly d = poly a % poly d := by
  let L := derivativeMul (poly d)
  have hf (p : List ℚ) : poly (rem (mul p (deriv d)) d) = L (poly p) := by
    rw [poly_rem, poly_mul, poly_deriv]
    rfl
  have hex : ∃ p ∈ degreeLT ℝ (deg d), L p = poly (rem a d) := by
    have hd := hs.ne_zero
    obtain ⟨u,v,he⟩ := hs
    refine ⟨(poly a * v) % poly d, ?_, ?_⟩
    · rw [mem_degreeLT, deg_eq, ← degree_eq_natDegree hd]
      exact degree_mod_lt _ hd
    · rw [poly_rem]
      apply Polynomial.mod_eq_of_dvd_sub
      refine ⟨-(poly a * u) - ((poly a * v) / poly d) * (poly d).derivative, ?_⟩
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      linear_combination poly a * he
  rw [← poly_rem]
  exact (linearSolve_spec _ _ _ L hf hex).2

theorem complex_asRat (a : List ℤ) :
    (poly (asRat a)).map (algebraMap ℝ ℂ) = (intPoly a).map (algebraMap ℤ ℂ) := by
  rw [← cast_intPoly, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

private theorem derivative_ne {D : ℂ[X]} (hs : D.Separable) {z : ℂ}
    (hz : D.eval z = 0) : D.derivative.eval z ≠ 0 := by
  rw [← coe_aeval_eq_eval]
  exact hs.aeval_derivative_ne_zero (by rw [coe_aeval_eq_eval]; exact hz)

theorem residueRep_eval (a d : List ℤ)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) {z : ℂ}
    (hz : z ∈ poles (intPoly d)) :
    ((poly (residueRep (asRat a) (asRat d))).map (algebraMap ℝ ℂ)).eval z =
      residue (intPoly a) (intPoly d) z := by
  have he := (mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have hr : (poly (asRat d)).Separable :=
    (Polynomial.separable_map (algebraMap ℝ ℂ)).mp (by rwa [complex_asRat])
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (residueRep_mod (asRat a) (asRat d) hr)
  rw [Polynomial.map_mod, Polynomial.map_mod, Polynomial.map_mul, ← derivative_map,
    complex_asRat, complex_asRat] at h
  rw [residue, eq_div_iff (derivative_ne hs he), ← eval_mul,
    ← eval_remainder _ he, h, eval_remainder _ he]

/-- Reduce modulo `d` after each multiplication. -/
private def modPow (d p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => rem (mul (modPow d p k) p) d

private theorem modPow_eval (d p : List ℚ) {z : ℂ}
    (hz : ((poly d).map (algebraMap ℝ ℂ)).eval z = 0) (k : ℕ) :
    ((poly (modPow d p k)).map (algebraMap ℝ ℂ)).eval z =
      ((poly p).map (algebraMap ℝ ℂ)).eval z ^ k := by
  induction k with
  | zero => simp [modPow, poly_cons]
  | succ k ih =>
    rw [modPow, poly_rem, Polynomial.map_mod, eval_remainder _ hz, poly_mul,
      Polynomial.map_mul, eval_mul, ih, pow_succ]

/-- Evaluate the top coefficient functional on the derivative times a power. -/
def residuePower (d p : List ℚ) (k : ℕ) : ℚ :=
  let b := rem (mul (modPow d p k) (deriv d)) d
  b[deg d - 1]?.getD 0 / lc d

private theorem residuePower_eq (d p : List ℚ) (k : ℕ) :
    (residuePower d p k : ℂ) =
      ell ((poly d).map (algebraMap ℝ ℂ))
        ((poly (modPow d p k) * (poly d).derivative).map (algebraMap ℝ ℂ)) := by
  rw [ell_map, ← poly_deriv, ← poly_mul, ell, ← poly_rem, coeff_poly, ← lc_eq,
    ← deg_eq, residuePower]
  simp

theorem residuePower_spec (a d : List ℤ)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) (k : ℕ) :
    (residuePower (asRat d) (residueRep (asRat a) (asRat d)) k : ℂ) =
      ∑ z ∈ poles (intPoly d), (residue (intPoly a) (intPoly d) z) ^ k := by
  rw [residuePower_eq, Polynomial.map_mul, ← derivative_map, complex_asRat, ell_eq_sum hs]
  refine Finset.sum_congr rfl fun z hz => ?_
  have he := (mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have he' : ((poly (asRat d)).map (algebraMap ℝ ℂ)).eval z = 0 := by
    rwa [complex_asRat]
  rw [eval_mul, mul_div_cancel_right₀ _ (derivative_ne hs he),
    modPow_eval _ _ he', residueRep_eval a d hs hz]

end PlanarHgas.DenseRat
