import PlanarHgas.Examples
import PlanarHgas.FactorResidue

/-! Explicit upper-half-plane certificates for both cubic examples of Section 4. -/

namespace PlanarHgas.CubicCertificate

open Polynomial Complex
open scoped ComplexConjugate
noncomputable section

def A (a b : ℝ) : ℝ[X] := (C a + C b * X^2) * (X^2 + 1)
def D : ℝ[X] := (X^2 + 1)^3
def U : ℂ[X] := (X - C I)^3

/-- The two summands of W/U give the simple and double pole terms. -/
def W (a b : ℝ) : ℂ[X] :=
  C (-((a : ℂ) + b)*I/4) * (X - C I)^2 + C (((b : ℂ)-a)/4) * (X - C I)

theorem parameter_chart (a t : ℝ) :
    parameterCubicP a 1 t + t * parameterCubicQ a 1 t = (A a a).eval t ∧
    (1 + t^2) * (parameterCubicQ a 1 t - t * parameterCubicP a 1 t) = D.eval t := by
  simp only [parameterCubicP, parameterCubicQ, A, D, eval_mul, eval_add, eval_C,
    eval_pow, eval_X, eval_one]
  constructor <;> ring

theorem lf_chart (t : ℝ) :
    lfCubicP 1 t + t * lfCubicQ 1 t = (A 4 (-6)).eval t ∧
    (1 + t^2) * (lfCubicQ 1 t - t * lfCubicP 1 t) = D.eval t ∧
    (A 4 (-6)).eval t / D.eval t = (4-6*t^2)/(1+t^2)^2 := by
  simp only [lfCubicP, lfCubicQ, A, D, eval_mul, eval_add, eval_C,
    eval_pow, eval_X, eval_one]
  refine ⟨by ring, by ring, ?_⟩
  rw [add_comm (t^2) 1]
  field_simp
  ring

theorem upper : U.Monic ∧ U.natDegree = 3 ∧ ∀ z ∈ U.roots, 0 < z.im := by
  refine ⟨(monic_X_sub_C _).pow _, by simp [U, natDegree_pow], ?_⟩
  intro z hz
  have h := (mem_roots ((monic_X_sub_C I).pow 3).ne_zero).mp hz
  simp [IsRoot, sub_eq_zero] at h
  simp [h]

private theorem quadratic : (X^2 + 1 : ℂ[X]) = (X - C I) * (X + C I) := by
  rw [mul_comm, ← sq_sub_sq, ← map_pow, I_sq, map_neg, map_one, sub_neg_eq_add]

theorem denominator :
    D.map ofRealHom = C (D.leadingCoeff : ℂ) * (U * coeffConj U) := by
  have hm : D.Monic := by
    simpa [D] using (monic_X_pow_add_C (1 : ℝ) (by decide : 2 ≠ 0)).pow 3
  rw [hm.leadingCoeff]
  simp [D, U, coeffConj, quadratic, mul_pow]

theorem triple : (D.map ofRealHom).rootMultiplicity I = 3 := by
  have hn : (X + C I : ℂ[X])^3 ≠ 0 := pow_ne_zero _ (by
    simpa [sub_eq_add_neg] using X_sub_C_ne_zero (-I))
  rw [D, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_pow, map_X,
    Polynomial.map_one, quadratic, mul_pow, mul_comm, rootMultiplicity_mul_X_sub_C_pow hn]
  have hi : ¬ IsRoot ((X + C I : ℂ[X])^3) I := by
    simp [IsRoot]
  rw [rootMultiplicity_eq_zero hi, zero_add]

theorem numerator (a b : ℝ) :
    (A a b).map ofRealHom =
      C (D.leadingCoeff : ℂ) * (W a b * coeffConj U + coeffConj (W a b) * U) := by
  have hm : D.Monic := by
    simpa [D] using (monic_X_pow_add_C (1 : ℝ) (by decide : 2 ≠ 0)).pow 3
  rw [hm.leadingCoeff]
  apply Polynomial.funext
  intro z
  simp [A, W, U, coeffConj]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, div_eq_mul_inv, pow_succ] <;> ring

theorem numerator_degree (a b : ℝ) : (W a b).natDegree < 3 := by
  refine (natDegree_add_le _ _).trans_lt (max_lt
    ((natDegree_C_mul_le _ _).trans_lt ?_) ((natDegree_C_mul_le _ _).trans_lt ?_))
  all_goals simp [natDegree_pow]

theorem top (a b : ℝ) : (W a b).coeff 2 = -((a : ℂ)+b)*I/4 := by
  have h := ((monic_X_sub_C I).pow 2).coeff_natDegree
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h
  rw [W, coeff_add, coeff_C_mul, coeff_C_mul, h,
    coeff_eq_zero_of_natDegree_lt (by simp : (X - C I).natDegree < 2)]
  ring

theorem repeated_root_example (a : ℝ) :
    A a a = C a * (X^2 + 1)^2 ∧
    W a a = C (-(a : ℂ)*I/2) * (X - C I)^2 ∧
    (W a a).coeff 2 = -(a : ℂ)*I/2 ∧
    turnIntegral (parameterCubicP a) (parameterCubicQ a) =
      -4 * Real.pi * ((W a a).coeff 2).im := by
  have wt : -((a : ℂ)+a)*I/4 = -(a : ℂ)*I/2 := by ring
  rw [top, wt]
  refine ⟨by unfold A; ring, by rw [W, wt]; simp, rfl, ?_⟩
  rw [parameter_cubic_turn]
  simp [div_eq_mul_inv]
  ring

theorem lf_example :
    (D.map ofRealHom).rootMultiplicity I = 3 ∧
    ((A 4 (-6)).map ofRealHom).rootMultiplicity I = 1 ∧
    (W 4 (-6)).coeff 2 = I/2 ∧
    turnIntegral lfCubicP lfCubicQ = -4 * Real.pi * ((W 4 (-6)).coeff 2).im := by
  have he : (W 4 (-6)).coeff 2 = I/2 := by rw [top]; push_cast; ring
  refine ⟨triple, ?_, he, ?_⟩
  · let p : ℂ[X] := (C 4 + C (-6) * X^2) * (X + C I)
    have hp : ¬ IsRoot p I := by
      norm_num [IsRoot, p, I_sq]
    have hn : p ≠ 0 := fun h => hp (by simp [h])
    have eq : (A 4 (-6)).map ofRealHom = p * (X - C I)^1 := by
      simp [A, p, quadratic]
      ring
    rw [eq, rootMultiplicity_mul_X_sub_C_pow hn, rootMultiplicity_eq_zero hp, zero_add]
  · rw [he, lf_cubic_turn]
    simp [div_eq_mul_inv]
    ring

end
end PlanarHgas.CubicCertificate
