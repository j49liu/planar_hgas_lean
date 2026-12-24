import PlanarHgas.PartialFractions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-! Partial fractions of rational inputs, with algebraic coefficients and complex evaluation. -/

namespace PlanarHgas

open Polynomial

private abbrev AlgNumbers := ↥(algebraicClosure ℚ ℂ)

/-- Evaluating through the algebraic numbers or through the reals agrees
because the two composite embeddings of the rationals coincide. -/
private theorem eval_through_algNumbers (P : ℚ[X]) (t : ℝ) :
    (P.map (algebraMap ℚ AlgNumbers)).eval₂ (algebraMap AlgNumbers ℂ) (t : ℂ) =
      Complex.ofReal ((P.map (algebraMap ℚ ℝ)).eval t) := by
  change _ = Complex.ofRealHom ((P.map (algebraMap ℚ ℝ)).eval t)
  rw [← eval₂_at_apply, eval₂_map, eval₂_map,
    RingHom.ext_rat ((algebraMap AlgNumbers ℂ).comp (algebraMap ℚ AlgNumbers))
      (Complex.ofRealHom.comp (algebraMap ℚ ℝ))]
  rfl

/-- Rational functions without real poles and with degree gap at least two
have a partial fraction expansion on ℝ with algebraic residues summing to zero. -/
theorem algebraic_fractions {A D : ℚ[X]} (hd : D ≠ 0)
    (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    ∃ (s : Finset ℂ) (n : ℂ → ℕ) (c : ℂ → ℕ → ℂ),
      (∀ z ∈ s, z.im ≠ 0) ∧ (∀ z ∈ s, 0 < n z) ∧
      (∀ z ∈ s, IsAlgebraic ℚ (c z 0)) ∧ (∑ z ∈ s, c z 0) = 0 ∧
      ∀ t : ℝ, Complex.ofReal ((A.map (algebraMap ℚ ℝ)).eval t /
          (D.map (algebraMap ℚ ℝ)).eval t) =
        ∑ z ∈ s, ∑ j ∈ Finset.range (n z), c z j / ((t : ℂ) - z) ^ (j + 1) := by
  classical
  let φ := algebraMap AlgNumbers ℂ
  let P := A.map (algebraMap ℚ AlgNumbers)
  let Q := D.map (algebraMap ℚ AlgNumbers)
  have hQ : Q ≠ 0 := Polynomial.map_ne_zero hd
  have hs : Q.Splits :=
    Splits.algebraicClosure ℂ (IsAlgClosed.splits (D.map (algebraMap ℚ ℂ)))
  have hgap : P = 0 ∨ P.natDegree + 2 ≤ Q.natDegree := by
    rcases h with h | h
    · left
      simp [P, h]
    · right
      simpa only [P, Q, natDegree_map] using h
  obtain ⟨b, hzero, heq⟩ := proper_fractions_map φ hs hQ hgap
  have hreal (t : ℝ) : Q.eval₂ φ (t : ℂ) ≠ 0 := by
    rw [show Q.eval₂ φ (t : ℂ) = _ from eval_through_algNumbers D t]
    exact Complex.ofReal_ne_zero.mpr (hne t)
  -- Extend the coefficient functions from the embedded roots to all of ℂ.
  let ψ := Function.invFun φ
  have hψ : ∀ z, ψ (φ z) = z := Function.leftInverse_invFun φ.injective
  let n := fun z => Q.rootMultiplicity (ψ z)
  let c := fun z j => φ (b (ψ z) j)
  refine ⟨Q.roots.toFinset.image φ, n, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz him
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hw0 : Q.eval w = 0 := (mem_roots hQ).mp (Multiset.mem_toFinset.mp hw)
    have hwℝ : ((φ w).re : ℂ) = φ w := Complex.ext rfl him.symm
    apply hreal (φ w).re
    rw [hwℝ, eval₂_at_apply, hw0, map_zero]
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    unfold n
    rw [hψ]
    exact (rootMultiplicity_pos hQ).mpr ((mem_roots hQ).mp (Multiset.mem_toFinset.mp hw))
  · intro z _
    exact mem_algebraicClosure_iff.mp (b (ψ z) 0).property
  · rw [Finset.sum_image φ.injective.injOn]
    simp only [c, hψ, ← map_sum, hzero, map_zero]
  · intro t
    rw [Complex.ofReal_div, ← eval_through_algNumbers A t, ← eval_through_algNumbers D t,
      Finset.sum_image φ.injective.injOn]
    simp only [n, c, hψ]
    exact heq t (hreal t)

end PlanarHgas
