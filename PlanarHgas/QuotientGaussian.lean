import PlanarHgas.QuotientNewton
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! The Gaussian rational coefficients in Lemma 6.4(ii) and in the
approximants Sₖ. -/

namespace PlanarHgas.Newton

open Polynomial

noncomputable section

/-- The subfield ℚ(i) of ℂ. -/
def gaussianRationals : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I}

private theorem representative {K : Type*} [Field K] [Algebra K ℂ] {i : K}
    (hi : algebraMap K ℂ i = Complex.I) {D : K[X]} {d : ℂ[X]}
    (hmap : D.map (algebraMap K ℂ) = d) (hd : d.Separable)
    (hne : ∀ z : ℂ, d.eval z = 0 → z.im ≠ 0) (k : ℕ) :
    ∃ p : K[X], p.degree < D.degree ∧ AdjoinRoot.mk D p = quotientIterate D i k ∧
      AdjoinRoot.mk d (p.map (algebraMap K ℂ)) = quotientIterate d Complex.I k := by
  have hn : D ≠ 0 := fun he => hd.ne_zero (by rw [← hmap, he, Polynomial.map_zero])
  have hroots (z : ℂ) : D.eval₂ (algebraMap K ℂ) z = d.eval z := by
    rw [← hmap, eval_map]
  have hne' (z : ℂ) (h : D.eval₂ (algebraMap K ℂ) z = 0) : z.im ≠ 0 :=
    hne z ((hroots z).symm.trans h)
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (quotientIterate D i k)
  have hp : AdjoinRoot.mk D (q % D) = quotientIterate D i k := (mk_remainder D q).trans hq
  refine ⟨q % D, degree_mod_lt q hn, hp, ?_⟩
  -- The representative over K and the complex iterate have identical
  -- evaluations. Separability makes those evaluations determine the class.
  apply (evaluationEquiv (IsAlgClosed.splits d) hd).injective
  simp only [evaluationEquiv, AlgEquiv.ofBijective_apply]
  funext z
  have hz : d.eval z.val = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp z.property)
  have he := (quotientIterate_spec hi hne' k).2 z.val ((hroots z.val).trans hz)
  rw [← hp, AdjoinRoot.lift_mk] at he
  rw [rootEvaluation_mk, eval_map, (quotientIterate_complex hne k).2 z, he]

variable {D : ℤ[X]}

/-- For an integer denominator, the reduced representative of the complex
iterate can be chosen with all its coefficients in ℚ(i). -/
theorem quotientIterate_gaussian (hd : (D.map (algebraMap ℤ ℂ)).Separable)
    (hne : ∀ z : ℂ, (D.map (algebraMap ℤ ℂ)).eval z = 0 → z.im ≠ 0) (k : ℕ) :
    ∃ p : (↥gaussianRationals)[X], p.degree < D.degree ∧
      AdjoinRoot.mk (D.map (algebraMap ℤ ℂ)) (p.map (algebraMap gaussianRationals ℂ)) =
        quotientIterate (D.map (algebraMap ℤ ℂ)) Complex.I k := by
  let i : gaussianRationals := ⟨Complex.I, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hmap : (D.map (algebraMap ℤ gaussianRationals)).map (algebraMap gaussianRationals ℂ) =
      D.map (algebraMap ℤ ℂ) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨p, hp, _, he⟩ := representative (i := i) rfl hmap hd hne k
  rw [degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ gaussianRationals)] at hp
  exact ⟨p, hp, he⟩

/-- With integer inputs A and D, the exact quotient-algebra approximant Sₖ
belongs to ℚ(i) as well. -/
theorem ellClass_newton_gaussian (A : ℤ[X]) (hd : (D.map (algebraMap ℤ ℂ)).Separable)
    (hne : ∀ z : ℂ, (D.map (algebraMap ℤ ℂ)).eval z = 0 → z.im ≠ 0) (k : ℕ) :
    let d := D.map (algebraMap ℤ ℂ)
    ellClass d (AdjoinRoot.mk d (A.map (algebraMap ℤ ℂ)) *
      ((1 + quotientIterate d Complex.I k) * AdjoinRoot.of d (2 : ℂ)⁻¹)) ∈
      gaussianRationals := by
  obtain ⟨p, _, hp⟩ := quotientIterate_gaussian hd hne k
  let d := D.map (algebraMap ℤ gaussianRationals)
  let φ := A.map (algebraMap ℤ gaussianRationals) * ((1 + p) * C (2 : gaussianRationals)⁻¹)
  let f := algebraMap gaussianRationals ℂ
  have hm (P : ℤ[X]) : (P.map (algebraMap ℤ gaussianRationals)).map f =
      P.map (algebraMap ℤ ℂ) := by
    unfold f
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hmem : f (ell d φ) ∈ gaussianRationals := (ell d φ).property
  rw [← ell_map] at hmem
  unfold d φ at hmem
  rw [hm D, ← ellClass_mk (IsAlgClosed.splits _) hd, Polynomial.map_mul, hm A,
    Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_C, map_inv₀, map_ofNat,
    map_mul (AdjoinRoot.mk _), map_mul (AdjoinRoot.mk _), map_add (AdjoinRoot.mk _),
    map_one (AdjoinRoot.mk _), AdjoinRoot.mk_C, hp] at hmem
  exact hmem

end

end PlanarHgas.Newton
