import PlanarHgas.SharpSeparation

/-!
# The subset polynomial in Lemma 6.6

We index the product by subsets, so coinciding sums retain their multiplicities.
The same descent argument applies to the product with the zero roots removed.
-/

namespace PlanarHgas.Newton
open Polynomial AlgebraicPoles
open scoped Classical
noncomputable section

variable {A D : ℤ[X]}

def scaledSum (A D : ℤ[X]) (T : Finset ℂ) : ℂ :=
  (delta D : ℂ) * ∑ z ∈ T, residue A D z

def subsetPolynomial (A D : ℤ[X]) : ℂ[X] :=
  ∏ T ∈ (poles D).powerset, (X - C (scaledSum A D T))

theorem scaledSum_integral (hn : 0 < D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) (ha : A.natDegree < D.natDegree)
    {T : Finset ℂ} (hT : T ⊆ poles D) : IsIntegral ℤ (scaledSum A D T) := by
  rw [scaledSum, Finset.mul_sum]
  apply IsIntegral.sum
  exact fun _ hz => delta_integral hn hs ha (hT hz)

private theorem fixed_integer {x : K} {y : ℂ} (hi : IsIntegral ℤ y)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, σ x = y) : y ∈ Set.range (algebraMap ℤ ℂ) := by
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have hd := conjugate_degree (x := x) (s := {y}) (fun σ => Finset.mem_singleton.mpr (h σ))
  have he : (minpoly ℚ y).natDegree = (minpoly ℚ x).natDegree := by
    rw [← h incl]
    exact congrArg natDegree (minpoly.algebraMap_eq (algebraMap K ℂ).injective _)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at he
  apply minpoly.natDegree_eq_one_iff.mp
  rw [Finset.card_singleton] at hd
  have hp := minpoly.natDegree_pos hi
  omega

private def scaledK (A D : ℤ[X]) (T : Finset K) : K :=
  (delta D : K) * ∑ z ∈ T, resK A D z

private theorem map_scaledK (σ : K →ₐ[ℚ] ℂ) (T : Finset K) :
    σ (scaledK A D T) = scaledSum A D (T.image σ) := by
  rw [scaledK, scaledSum, map_mul, map_intCast, map_residues]

private theorem descend (hn : 0 < D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) (ha : A.natDegree < D.natDegree)
    (S : Finset (Finset K)) (T : Finset (Finset ℂ))
    (hS : ∀ σ : K →ₐ[ℚ] ℂ, S.image (Finset.image σ) = T)
    (hT : ∀ t ∈ T, t ⊆ poles D) :
    ∃ p : ℤ[X], p.map (algebraMap ℤ ℂ) = ∏ t ∈ T, (X - C (scaledSum A D t)) := by
  let F : K[X] := ∏ t ∈ S, (X - C (scaledK A D t))
  let G : ℂ[X] := ∏ t ∈ T, (X - C (scaledSum A D t))
  have hm (σ : K →ₐ[ℚ] ℂ) : F.map σ.toRingHom = G := by
    unfold F G
    rw [Polynomial.map_prod, ← hS σ, Finset.prod_image (g := Finset.image σ)
      (Finset.image_injective (f := ⇑σ) σ.injective).injOn]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun z => X - C z) (map_scaledK σ t)
  have hi : G ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
    refine Subsemiring.prod_mem _ fun t ht => ?_
    let a : integralClosure ℤ ℂ :=
      ⟨scaledSum A D t, (mem_integralClosure_iff _ _).mpr
        (scaledSum_integral hn hs ha (hT t ht))⟩
    refine ⟨X - C a, ?_⟩
    change (X - C a).map (algebraMap (integralClosure ℤ ℂ) ℂ) = _
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  change G ∈ lifts (algebraMap ℤ ℂ)
  apply (lifts_iff_coeff_lifts G).mpr
  intro i
  refine fixed_integer (x := F.coeff i) ?_ fun σ => ?_
  · obtain ⟨a,ha⟩ := (lifts_iff_coeff_lifts G).mp hi i
    rw [← ha]
    exact (mem_integralClosure_iff ℤ ℂ).mp a.property
  · change σ.toRingHom (F.coeff i) = _
    rw [← coeff_map, hm]

private theorem all_subsets (D : ℤ[X]) (σ : K →ₐ[ℚ] ℂ) :
    (rootsK D).powerset.image (Finset.image σ) = (poles D).powerset := by
  rw [← Finset.powerset_image, map_poles]

theorem subsetPolynomial_integer (hn : 0 < D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) (ha : A.natDegree < D.natDegree) :
    ∃ p : ℤ[X], p.Monic ∧ p.natDegree = 2 ^ D.natDegree ∧
      p.map (algebraMap ℤ ℂ) = subsetPolynomial A D := by
  obtain ⟨p,hp⟩ := descend hn hs ha _ _ (all_subsets D) (fun _ h => Finset.mem_powerset.mp h)
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  refine ⟨p,monic_of_injective hi ?_,?_,hp⟩
  · rw [hp]
    exact monic_prod_X_sub_C _ _
  · rw [← natDegree_map_eq_of_injective hi, hp, natDegree_prod_of_monic _ _
      (fun _ _ => monic_X_sub_C _)]
    simp [Finset.card_powerset, poles_card hs]

def nonzeroSubsets (A D : ℤ[X]) : Finset (Finset ℂ) :=
  (poles D).powerset.filter (fun t => scaledSum A D t ≠ 0)

/-- The constant term after dropping the zero roots gives the product,
up to sign, as a nonzero integer. -/
theorem subset_product_integer (hn : 0 < D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) (ha : A.natDegree < D.natDegree) :
    ∃ b : ℤ, b ≠ 0 ∧ (b : ℂ) = ∏ t ∈ nonzeroSubsets A D, -scaledSum A D t := by
  let S := (rootsK D).powerset.filter (fun t => scaledK A D t ≠ 0)
  have hS (σ : K →ₐ[ℚ] ℂ) : S.image (Finset.image σ) = nonzeroSubsets A D := by
    rw [nonzeroSubsets, ← all_subsets D σ, Finset.filter_image]
    simp only [← map_scaledK, ne_eq, map_eq_zero]
    rfl
  obtain ⟨p,hp⟩ := descend hn hs ha _ _ hS
    (fun t ht => Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)
  have he : (p.coeff 0 : ℂ) = ∏ t ∈ nonzeroSubsets A D, -scaledSum A D t := by
    change algebraMap ℤ ℂ (p.coeff 0) = _
    rw [← coeff_map, coeff_zero_eq_eval_zero, hp, eval_prod]
    simp
  refine ⟨_,fun h => ?_,he⟩
  exact (Finset.prod_ne_zero_iff.mpr (fun t ht => neg_ne_zero.mpr
    (Finset.mem_filter.mp ht).2)) (he.symm.trans (by rw [h, Int.cast_zero]))

end
end PlanarHgas.Newton
