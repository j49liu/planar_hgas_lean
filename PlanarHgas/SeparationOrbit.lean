import PlanarHgas.AlgebraicPoles

/-! Every conjugate of the scaled upper sum comes from a subset of the roots.
We count the possible images without assuming that different subsets give
different sums. -/
namespace PlanarHgas.Newton
open Polynomial
open scoped Classical
noncomputable section

open AlgebraicPoles

/-- The algebraic integer obtained by clearing denominators has at most
2^n possible images. Each is bounded by the same subset-sum estimate. -/
theorem subset_product_bound {A D : ℤ[X]} (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hdeg : A.natDegree < D.natDegree) {B : ℝ} (hB : 1 ≤ B)
    (hcap : ∀ s ⊆ poles D, ‖scale D * ∑ z ∈ s, residue A D z‖ ≤ B)
    (hne : upperSum (poles D) (residue A D) ≠ 0) :
    1 ≤ B ^ (2 ^ D.natDegree - 1 : ℕ) * ‖scale D * upperSum (poles D) (residue A D)‖ := by
  let T := (rootsK D).filter (fun z => 0 < (incl z).im)
  let x := scaleK D * ∑ z ∈ T, resK A D z
  let S := (poles D).powerset.image (fun U => scale D * ∑ z ∈ U, residue A D z)
  have hT (σ : K →ₐ[ℚ] ℂ) : T.image σ ⊆ poles D := by
    rw [← map_poles σ D]
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  have he : algebraMap K ℂ x = scale D * upperSum (poles D) (residue A D) := by
    change incl x = _
    unfold x upperSum
    rw [map_mul, map_scale, map_residues, ← map_poles incl D, Finset.filter_image]
  have hi : IsIntegral ℤ (algebraMap K ℂ x) := by
    rw [he, upperSum, Finset.mul_sum]
    apply IsIntegral.sum
    exact fun z hz => scaled_integral hs hdeg z (Finset.mem_filter.mp hz).1
  have hx : x ≠ 0 := fun h => (mul_ne_zero (scale_nonzero hs) hne)
    (by rw [← he, h, map_zero])
  have hall (σ : K →ₐ[ℚ] ℂ) : σ x ∈ S := by
    refine Finset.mem_image.mpr ⟨T.image σ, Finset.mem_powerset.mpr (hT σ), ?_⟩
    unfold x
    rw [map_mul, map_scale, map_residues]
  have hS (z : ℂ) (hz : z ∈ S) : ‖z‖ ≤ B := by
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hz
    exact hcap U (Finset.mem_powerset.mp hU)
  have hcard : S.card ≤ 2 ^ D.natDegree := by
    apply Finset.card_image_le.trans
    rw [Finset.card_powerset, poles_card hs]
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have h := conjugate_lower_bound hi hx hall hB hS
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hB (Nat.sub_le_sub_right hcard 1)) (norm_nonneg _))

/-- An embedding may change the sign of i. Taking the complement of a
half-size subset absorbs that sign because the full sum vanishes. -/
theorem upper_degree {A D : ℤ[X]}
    (hcard : (poles D).card = 2 * ((poles D).filter (fun z => 0 < z.im)).card)
    (hzero : ∑ z ∈ poles D, residue A D z = 0) :
    (minpoly ℚ (Complex.I * upperSum (poles D) (residue A D))).natDegree ≤
      (poles D).card.choose ((poles D).card / 2) := by
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have hi : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  let i : K := ⟨Complex.I, mem_algebraicClosure_iff.mpr hi⟩
  let T := (rootsK D).filter (fun z => 0 < (incl z).im)
  let x := i * ∑ z ∈ T, resK A D z
  have hT : T.image incl = (poles D).filter (fun z => 0 < z.im) := by
    rw [← map_poles incl D, Finset.filter_image]
  have hsize : (poles D).card = 2 * T.card := by
    rw [hcard, ← hT, Finset.card_image_of_injective _ (show Function.Injective ⇑incl from incl.injective)]
  have he : algebraMap K ℂ x = Complex.I * upperSum (poles D) (residue A D) := by
    change incl x = _
    unfold x upperSum
    rw [map_mul, map_residues, hT]
    rfl
  let S := ((poles D).powersetCard T.card).image
    (fun U => Complex.I * ∑ z ∈ U, residue A D z)
  have hall (σ : K →ₐ[ℚ] ℂ) : σ x ∈ S := by
    have hsub : T.image σ ⊆ poles D := by
      rw [← map_poles σ D]
      exact Finset.image_subset_image (Finset.filter_subset _ _)
    have hc : (T.image σ).card = T.card :=
      Finset.card_image_of_injective _ (show Function.Injective ⇑σ from σ.injective)
    have hi2 : i ^ 2 = -1 := by
      apply incl.injective
      rw [map_pow, map_neg, map_one]
      exact Complex.I_sq
    have hs : (σ i) ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, hi2, map_neg, map_one, Complex.I_sq]
    unfold x
    rw [map_mul, map_residues]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact Finset.mem_image.mpr ⟨T.image σ, Finset.mem_powersetCard.mpr ⟨hsub,hc⟩, by rw [h]⟩
    · refine Finset.mem_image.mpr ⟨poles D \ T.image σ,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hsub, hc, hsize]; omega
      · have hz := (Finset.sum_sdiff (f := residue A D) hsub).trans hzero
        rw [h, eq_neg_of_add_eq_zero_left hz, mul_neg, neg_mul]
  rw [← he, minpoly.algebraMap_eq (algebraMap K ℂ).injective]
  apply (conjugate_degree hall).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_middle _ _

end
end PlanarHgas.Newton
