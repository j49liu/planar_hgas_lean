import PlanarHgas.QuotientMatrix

/-! Polynomial and scalar multiplication matrices for the Gaussian quotient. -/

namespace PlanarHgas.Newton

open Polynomial

variable {D : ℤ[X]}

/-- A rational constant embeds through the coefficient field as a scalar. -/
private theorem gaussian_scalar (g : (↥gaussianRationals)[X]) (c : ℚ) :
    AdjoinRoot.of g (algebraMap ℚ gaussianRationals c) =
      algebraMap ℚ (AdjoinRoot g) c := by
  rw [IsScalarTower.algebraMap_apply ℚ gaussianRationals (AdjoinRoot g) c,
    AdjoinRoot.algebraMap_eq]

/-- Evaluate the integer numerator on the rational multiplication matrix
of the quotient generator, using all slots below the denominator degree. -/
theorem gaussian_polynomial_matrix (hn : 0 < D.natDegree) (A : ℤ[X])
    (ha : A.natDegree < D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Algebra.leftMulMatrix b (AdjoinRoot.mk g (A.map (algebraMap ℤ gaussianRationals))) =
      ∑ i : Fin D.natDegree, (A.coeff i.val : ℚ) •
        (Algebra.leftMulMatrix b (AdjoinRoot.root g)) ^ i.val := by
  intro b g
  have ha' : (A.map (algebraMap ℤ gaussianRationals)).natDegree < D.natDegree :=
    natDegree_map_le.trans_lt ha
  rw [← AdjoinRoot.aeval_eq, aeval_def, eval₂_eq_sum_range' _ ha',
    ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : algebraMap ℤ gaussianRationals (A.coeff i.val) =
      algebraMap ℚ gaussianRationals (A.coeff i.val : ℚ) := by
    rw [map_intCast]
    rfl
  rw [coeff_map, hc, AdjoinRoot.algebraMap_eq, gaussian_scalar, ← Algebra.smul_def,
    map_smul, map_pow]

/-- The scalar used to halve a Newton update acts as half the identity. -/
theorem gaussian_half_matrix (hn : 0 < D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Algebra.leftMulMatrix b (AdjoinRoot.of g (2 : gaussianRationals)⁻¹) =
      (1 / 2 : ℚ) • (1 : Matrix (Fin 2 × Fin D.natDegree) (Fin 2 × Fin D.natDegree) ℚ) := by
  intro b g
  have he : (2 : gaussianRationals)⁻¹ = algebraMap ℚ gaussianRationals (1 / 2) := by
    rw [one_div, map_inv₀, map_ofNat]
  rw [he, gaussian_scalar, Algebra.algebraMap_eq_smul_one, map_smul, map_one]

end PlanarHgas.Newton

