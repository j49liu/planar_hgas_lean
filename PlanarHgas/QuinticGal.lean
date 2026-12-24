import PlanarHgas.QuinticDisk
import PlanarHgas.QuinticFactors
import PlanarHgas.QuinticGalCycle
import PlanarHgas.QuinticGalFrob
import Mathlib.FieldTheory.AbelRuffini

/-! The Galois group of X⁵ − X + 1 over ℚ and the obstruction to radicals. -/

namespace PlanarHgas.Quintic

open NumberField Polynomial Equiv

theorem quinticRat_eq : quinticRat = X^5 - X + 1 := by simp [quinticRat, quinticLabel]

theorem irreducible_rat : Irreducible quinticRat :=
  quinticRat_eq.symm ▸ quintic_rational_irreducible

private theorem monic_int : (X ^ 5 - X + 1 : ℤ[X]).Monic := by
  rw [Monic.def, leadingCoeff, quintic_degree_over]
  simp [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]

section Roots

variable {K : Type*} [Field K] [NumberField K]

private theorem root_equation (x : quinticRat.rootSet K) : (x : K)^5 - x + 1 = 0 := by
  simpa [quinticRat_eq] using (mem_rootSet.mp x.2).2

private noncomputable def rootInteger (x : quinticRat.rootSet K) : 𝓞 K :=
  ⟨x, ⟨_, monic_int, by simpa using root_equation x⟩⟩

private theorem rootInteger_equation (x : quinticRat.rootSet K) :
    rootInteger x ^ 5 - rootInteger x + 1 = 0 := by
  apply RingOfIntegers.ext
  simp only [map_add, map_sub, map_pow, map_one, map_zero]
  exact root_equation x

end Roots

theorem card_roots (K : Type*) [Field K] [NumberField K]
    [hs : Fact ((quinticRat.map (algebraMap ℚ K)).Splits)] :
    Fintype.card (quinticRat.rootSet K) = 5 := by
  rw [card_rootSet_eq_natDegree quintic_separable hs.out, quinticRat_eq, quintic_degree_over]

/-- Frobenius at two permutes the roots in a 2-cycle and a 3-cycle. -/
theorem exists_cycle_two_three (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    [Fact ((quinticRat.map (algebraMap ℚ K)).Splits)] [DecidableEq (quinticRat.rootSet K)] :
    ∃ τ : quinticRat.Gal, (Gal.galActionHom quinticRat K τ).cycleType = {2, 3} ∧
      (Gal.galActionHom quinticRat K (τ ^ 3)).IsSwap := by
  obtain ⟨Q, σ, hQ, h2, hf⟩ := exists_frob_two K
  let τ := Gal.restrict quinticRat K σ
  let ρ := Gal.galActionHom quinticRat K τ
  let r (x : quinticRat.rootSet K) := Ideal.Quotient.mk Q (rootInteger x)
  have hinj : Function.Injective r := by
    intro x y he
    have h := root_reduction_injective (Ideal.Quotient.mk Q) h2 (rootInteger_equation x)
      (rootInteger_equation y) he
    exact Subtype.ext (congrArg (algebraMap (𝓞 K) K) h)
  have hpow (x : quinticRat.rootSet K) : r (ρ x) = r x ^ 2 := by
    have he : rootInteger (ρ x) = σ • rootInteger x :=
      RingOfIntegers.ext (Gal.galActionHom_restrict quinticRat K σ x)
    exact (congrArg (Ideal.Quotient.mk Q) he).trans (hf (rootInteger x))
  have hper (x : quinticRat.rootSet K) :
      r x ^ 2 ≠ r x ∧ (r x ^ 4 = r x ∨ r x ^ 8 = r x) := by
    apply root_periods h2
    simpa only [r, map_add, map_sub, map_pow, map_one, map_zero] using
      congrArg (Ideal.Quotient.mk Q) (rootInteger_equation x)
  refine ⟨τ, ?_⟩
  rw [map_pow]
  apply cycle_type_of_periods (card_roots K) ρ
  · exact fun x h => (hper x).1 ((hpow x).symm.trans (congrArg r h))
  · intro x
    rcases (hper x).2 with h | h
    · left
      apply hinj
      rw [sq, Perm.mul_apply, hpow, hpow, ← pow_mul]
      exact h
    · right
      apply hinj
      rw [pow_succ, sq, Perm.mul_apply, Perm.mul_apply, hpow, hpow, hpow, ← pow_mul, ← pow_mul]
      exact h

/-- The degree is prime, so irreducibility and Cauchy's theorem give a full cycle. -/
theorem exists_cycle_five (K : Type*) [Field K] [NumberField K]
    [Fact ((quinticRat.map (algebraMap ℚ K)).Splits)] [DecidableEq (quinticRat.rootSet K)] :
    ∃ σ : quinticRat.Gal, (Gal.galActionHom quinticRat K σ).IsCycle ∧
      (Gal.galActionHom quinticRat K σ).support = Finset.univ := by
  have hd : quinticRat.natDegree = 5 := by rw [quinticRat_eq, quintic_degree_over]
  have hp : quinticRat.natDegree.Prime := by rw [hd]; decide
  have hdiv := Gal.prime_degree_dvd_card irreducible_rat hp
  rw [hd] at hdiv
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 5 hdiv
  have ho : orderOf (Gal.galActionHom quinticRat K σ) = Fintype.card (quinticRat.rootSet K) := by
    rw [orderOf_injective _ (Gal.galActionHom_injective quinticRat K), hσ, card_roots]
  have hc := Perm.isCycle_of_prime_order'' (by rw [card_roots]; decide) ho
  exact ⟨σ, hc, Finset.eq_univ_of_card _ (hc.orderOf.symm.trans ho)⟩

/-- A full cycle and the cube of Frobenius generate all permutations of the roots. -/
theorem gal_action_bijective (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    [Fact ((quinticRat.map (algebraMap ℚ K)).Splits)] :
    Function.Bijective (Gal.galActionHom quinticRat K) := by
  classical
  obtain ⟨σ, hcyc, hs⟩ := exists_cycle_five K
  obtain ⟨τ, _, hswap⟩ := exists_cycle_two_three K
  have hp : (Fintype.card (quinticRat.rootSet K)).Prime := by rw [card_roots]; decide
  refine ⟨Gal.galActionHom_injective quinticRat K, MonoidHom.range_eq_top.mp ?_⟩
  rw [eq_top_iff, ← Perm.closure_prime_cycle_swap hp hcyc hs hswap, Subgroup.closure_le,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨⟨σ, rfl⟩, ⟨τ ^ 3, rfl⟩⟩

/-- The Galois group of the explicit quintic is S₅. -/
noncomputable def galEquivSymm : quinticRat.Gal ≃* Perm (Fin 5) := by
  let K := quinticRat.SplittingField
  letI : NumberField K := NumberField.of_module_finite ℚ K
  letI : IsSplittingField ℚ K quinticRat := IsSplittingField.splittingField quinticRat
  letI : IsGalois ℚ K := IsGalois.of_separable_splitting_field quintic_separable
  letI : Fact ((quinticRat.map (algebraMap ℚ K)).Splits) := ⟨IsSplittingField.splits K quinticRat⟩
  exact (MulEquiv.ofBijective _ (gal_action_bijective K)).trans
    (Equiv.permCongrHom (Fintype.equivFinOfCardEq (card_roots K)))

theorem gal_not_solvable : ¬ IsSolvable quinticRat.Gal := by
  intro h
  exact Perm.fin_5_not_solvable
    (solvable_of_surjective (f := galEquivSymm.toMonoidHom) galEquivSymm.surjective)

/-- No root belongs to a radical extension of the rationals, even if the
intermediate radicals are taken in a larger field. -/
theorem root_not_by_radicals {E : Type*} [Field E] [Algebra ℚ E] {x : E}
    (hx : x^5 - x + 1 = 0) : x ∉ solvableByRad ℚ E := by
  intro h
  exact gal_not_solvable (isSolvable_gal_of_irreducible h irreducible_rat
    (by simpa [quinticRat_eq] using hx))

/-- The real root used for the threshold cannot be expressed by complex radicals. -/
theorem not_by_radicals {α : ℝ} (h : quinticLabel.represents α) :
    (α : ℂ) ∉ solvableByRad ℚ ℂ :=
  root_not_by_radicals (quintic_disk_root h).2.1

end PlanarHgas.Quintic
