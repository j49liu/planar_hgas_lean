import PlanarHgas.QuotientGaussian
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The multiplication-matrix inverse formula in the rational coordinates
used for Newton iteration in Section 6. -/

namespace PlanarHgas.Newton
open Polynomial Matrix Module

noncomputable section

/-- Multiplication by a unit is nonsingular. Its inverse vector is recovered
by applying the adjugate to the vector of 1 and dividing by the determinant. -/
theorem inverse_coordinates {A ι : Type*} [CommRing A] [Algebra ℚ A]
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ A) {x : A} (hx : IsUnit x) :
    let M := Algebra.leftMulMatrix b x
    M.det ≠ 0 ∧ (b.repr (Ring.inverse x) : ι → ℚ) =
      M.det⁻¹ • (M.adjugate *ᵥ (b.repr 1 : ι → ℚ)) := by
  intro M
  have hd : M.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det M).mp (hx.map (Algebra.leftMulMatrix b))).ne_zero
  have he : M *ᵥ b.repr (Ring.inverse x) = (b.repr 1 : ι → ℚ) := by
    rw [show M = Algebra.leftMulMatrix b x from rfl, Algebra.leftMulMatrix_mulVec_repr,
      Ring.mul_inverse_cancel x hx]
  refine ⟨hd, ?_⟩
  rw [← he, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ hd]

def gaussianI : gaussianRationals := IntermediateField.AdjoinSimple.gen ℚ Complex.I

private theorem integral_I : IsIntegral ℚ Complex.I :=
  ⟨X ^ 2 + C 1, monic_X_pow_add_C _ (by decide), by simp [Complex.I_sq]⟩

private theorem dim_I : (IntermediateField.adjoin.powerBasis integral_I).dim = 2 := by
  rw [IntermediateField.adjoin.powerBasis_dim]
  have hu : (minpoly ℚ Complex.I).natDegree ≤ 2 := by
    have h : aeval Complex.I (X ^ 2 + C 1 : ℚ[X]) = 0 := by simp [Complex.I_sq]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ Complex.I h)
      (monic_X_pow_add_C _ (by decide)).ne_zero).trans_eq natDegree_X_pow_add_C
  have h₁ : (minpoly ℚ Complex.I).natDegree ≠ 1 := by
    rw [Ne, minpoly.natDegree_eq_one_iff]
    rintro ⟨r, hr⟩
    change (r : ℂ) = Complex.I at hr
    simpa using congrArg Complex.im hr
  have hp := minpoly.natDegree_pos integral_I
  omega

/-- The Gaussian quotient is a rational algebra, also for reducible D. -/
abbrev GaussianQuotient (D : ℤ[X]) := AdjoinRoot (D.map (algebraMap ℤ gaussianRationals))

variable {D : ℤ[X]}

private theorem gaussian_map_degree (hD : D ≠ 0) :
    (AdjoinRoot.powerBasis ((Polynomial.map_ne_zero_iff
      (FaithfulSMul.algebraMap_injective ℤ gaussianRationals)).mpr hD)).dim = D.natDegree := by
  rw [AdjoinRoot.powerBasis_dim, natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective ℤ gaussianRationals)]

def gaussianFieldBasis : Basis (Fin 2) ℚ gaussianRationals :=
  (IntermediateField.adjoin.powerBasis integral_I).basis.reindex (finCongr dim_I)

theorem gaussianFieldBasis_apply (j : Fin 2) : gaussianFieldBasis j = gaussianI ^ j.val := by
  let b := IntermediateField.adjoin.powerBasis integral_I
  exact (b.basis.reindex_apply (finCongr dim_I) j).trans
    ((b.basis_eq_pow _).trans (by unfold b; rw [IntermediateField.adjoin.powerBasis_gen]; rfl))

/-- The two rows of the basis consist of the powers of z and of i times
those powers, indexed from zero. -/
def gaussianBasis (hD : D ≠ 0) : Basis (Fin 2 × Fin D.natDegree) ℚ (GaussianQuotient D) :=
  gaussianFieldBasis.smulTower
    ((AdjoinRoot.powerBasis ((Polynomial.map_ne_zero_iff
      (FaithfulSMul.algebraMap_injective ℤ gaussianRationals)).mpr hD)).basis.reindex
        (finCongr (gaussian_map_degree hD)))

theorem gaussianBasis_apply (hD : D ≠ 0) (j : Fin 2) (r : Fin D.natDegree) :
    gaussianBasis hD (j, r) = gaussianI ^ j.val •
      AdjoinRoot.root (D.map (algebraMap ℤ gaussianRationals)) ^ r.val := by
  rw [gaussianBasis, Basis.smulTower_apply, gaussianFieldBasis_apply, Basis.reindex_apply,
    PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen]
  rfl

theorem gaussianQuotient_dimension (hD : D ≠ 0) :
    Module.finrank ℚ (GaussianQuotient D) = 2 * D.natDegree := by
  rw [Module.finrank_eq_card_basis (gaussianBasis hD), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- The coordinate vector of the identity has a single nonzero entry at
the zeroth power of both i and z. -/
theorem gaussianBasis_one (hn : 0 < D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    (b.repr 1 : Fin 2 × Fin D.natDegree → ℚ) = Pi.single (0, ⟨0, hn⟩) 1 := by
  intro b
  have h : b (0, ⟨0, hn⟩) = 1 := by
    unfold b
    rw [gaussianBasis_apply]
    simp
  rw [← h, Basis.repr_self, Finsupp.single_eq_pi_single]

/-- Each Gaussian Newton iterate gives a nonsingular rational matrix of
size 2n. The inverse coordinates are the first column of the adjugate
divided by the determinant. -/
theorem quotientIterate_matrix (hn : 0 < D.natDegree)
    (hne : ∀ z : ℂ, (D.map (algebraMap ℤ ℂ)).eval z = 0 → z.im ≠ 0) (k : ℕ) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let x := quotientIterate (D.map (algebraMap ℤ gaussianRationals)) gaussianI k
    let M := Algebra.leftMulMatrix b x
    M.det ≠ 0 ∧ (b.repr (Ring.inverse x) : Fin 2 × Fin D.natDegree → ℚ) =
      M.det⁻¹ • (M.adjugate *ᵥ Pi.single (0, ⟨0, hn⟩) 1) := by
  intro b x M
  have hroot (z : ℂ) (hz : (D.map (algebraMap ℤ gaussianRationals)).eval₂
      (algebraMap gaussianRationals ℂ) z = 0) : z.im ≠ 0 := by
    apply hne z
    rw [← eval_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hz
    exact hz
  have hunit : IsUnit x :=
    (quotientIterate_spec (i := gaussianI) rfl hroot k).1
  rw [← gaussianBasis_one hn]
  exact inverse_coordinates b hunit

end
end PlanarHgas.Newton
