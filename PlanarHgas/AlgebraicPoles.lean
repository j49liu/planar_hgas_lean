import PlanarHgas.SeparationScale
import PlanarHgas.ConjugateBound

/-! Algebraic poles and their images under field embeddings. -/
namespace PlanarHgas.Newton.AlgebraicPoles
open Polynomial
open scoped Classical
noncomputable section

abbrev K := ↥(algebraicClosure ℚ ℂ)
abbrev incl : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
def rootsK (D : ℤ[X]) := (D.map (algebraMap ℤ K)).roots.toFinset
def resK (A D : ℤ[X]) (z : K) :=
  (A.map (algebraMap ℤ K)).eval z / (D.map (algebraMap ℤ K)).derivative.eval z
def scaleK (D : ℤ[X]) :=
  ∏ z ∈ rootsK D, (D.leadingCoeff : K) ^ (D.natDegree - 1) *
    (D.map (algebraMap ℤ K)).derivative.eval z

theorem map_poly (σ : K →ₐ[ℚ] ℂ) (D : ℤ[X]) :
    (D.map (algebraMap ℤ K)).map σ.toRingHom = D.map (algebraMap ℤ ℂ) := by
  rw [Polynomial.map_map, RingHom.ext_int (σ.toRingHom.comp (algebraMap ℤ K)) (algebraMap ℤ ℂ)]

theorem map_poles (σ : K →ₐ[ℚ] ℂ) (D : ℤ[X]) :
    (rootsK D).image σ = poles D := by
  unfold rootsK poles
  have hs : ((D.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)).Splits :=
    Splits.algebraicClosure ℂ (IsAlgClosed.splits ((D.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)))
  rw [Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ K).comp (algebraMap ℤ ℚ))
    (algebraMap ℤ K)] at hs
  rw [← map_poly σ D, hs.roots_map, Multiset.toFinset_map]
  rfl

theorem map_eval (σ : K →ₐ[ℚ] ℂ) (D : ℤ[X]) (z : K) :
    σ ((D.map (algebraMap ℤ K)).eval z) = (D.map (algebraMap ℤ ℂ)).eval (σ z) := by
  rw [← map_poly σ D]
  exact (eval_map_apply σ.toRingHom z).symm

theorem map_scale (σ : K →ₐ[ℚ] ℂ) (D : ℤ[X]) :
    σ (scaleK D) = scale D := by
  unfold scaleK scale
  rw [map_prod, ← map_poles σ, Finset.prod_image (g := ⇑σ) σ.injective.injOn]
  simp only [map_mul, map_pow, map_intCast, derivative_map, map_eval]

theorem map_residues (σ : K →ₐ[ℚ] ℂ) (A D : ℤ[X]) (T : Finset K) :
    σ (∑ z ∈ T, resK A D z) = ∑ z ∈ T.image σ, residue A D z := by
  rw [map_sum, Finset.sum_image (g := ⇑σ) σ.injective.injOn]
  simp only [resK, residue, map_div₀, derivative_map, map_eval]

theorem map_residue (σ : K →ₐ[ℚ] ℂ) (A D : ℤ[X]) (z : K) :
    σ (resK A D z) = residue A D (σ z) := by
  simp only [resK, residue, map_div₀, derivative_map, map_eval]

end
end PlanarHgas.Newton.AlgebraicPoles
