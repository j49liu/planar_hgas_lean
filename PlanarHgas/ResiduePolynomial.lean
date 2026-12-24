import PlanarHgas.AlgebraicPoles

/-! A rational polynomial of degree n² for all imaginary parts of the residues.
The double product is the monic normalization of the second resultant in
Section 7. Its rationality follows by swapping the two indices. -/
namespace PlanarHgas.Newton
open Polynomial AlgebraicPoles
open scoped Classical ComplexConjugate
noncomputable section

private theorem rational_poly {P : K[X]} {Q : ℂ[X]}
    (he : ∀ σ : K →ₐ[ℚ] ℂ, P.map σ.toRingHom = Q) :
    ∃ R : ℚ[X], R.map (algebraMap ℚ ℂ) = Q := by
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have h : P ∈ lifts (algebraMap ℚ K) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    have hall (σ : K →ₐ[ℚ] ℂ) : σ (P.coeff j) ∈ ({Q.coeff j} : Finset ℂ) := by
      rw [Finset.mem_singleton, ← he σ, coeff_map]
      rfl
    have hl := conjugate_degree hall
    rw [Finset.card_singleton] at hl
    have hg := minpoly.natDegree_pos (A := ℚ) (Algebra.IsIntegral.isIntegral (P.coeff j))
    exact minpoly.natDegree_eq_one_iff.mp (Nat.le_antisymm hl hg)
  obtain ⟨R,hR⟩ := h
  refine ⟨R,?_⟩
  change R.map (algebraMap ℚ K) = P at hR
  rw [← he incl, ← hR, Polynomial.map_map,
    RingHom.ext_rat (incl.toRingHom.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]

theorem residue_polynomial (A D : ℤ[X]) :
    ∃ R : ℚ[X], R.map (algebraMap ℚ ℂ) =
      ∏ z ∈ poles D, (X - C (residue A D z)) := by
  apply rational_poly (P := ∏ z ∈ rootsK D, (X - C (resK A D z)))
  intro σ
  have he (z : K) : σ.toRingHom z = σ z := rfl
  rw [← map_poles σ, Finset.prod_image (g := ⇑σ) σ.injective.injOn, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, he, map_residue]

def differences (A D : ℤ[X]) : ℂ[X] :=
  ∏ z ∈ poles D, ∏ w ∈ poles D, (X - C ((residue A D z - residue A D w) / (2 * Complex.I)))

theorem differences_rational (A D : ℤ[X]) :
    ∃ R : ℚ[X], R.map (algebraMap ℚ ℂ) = differences A D := by
  have hi : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  let i : K := ⟨Complex.I, mem_algebraicClosure_iff.mpr hi⟩
  apply rational_poly (P := ∏ z ∈ rootsK D, ∏ w ∈ rootsK D,
    (X - C ((resK A D z - resK A D w) / (2 * i))))
  intro σ
  have he (z : K) : σ.toRingHom z = σ z := rfl
  have hi2 : i ^ 2 = -1 := by
    apply incl.injective
    rw [map_pow, map_neg, map_one]
    exact Complex.I_sq
  have hs : (σ i) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, hi2, map_neg, map_one, Complex.I_sq]
  unfold differences
  rw [← map_poles σ]
  simp only [Finset.prod_image (g := ⇑σ) σ.injective.injOn, Polynomial.map_prod,
    Polynomial.map_sub, map_X, map_C, he, map_div₀, map_sub, map_mul,
    map_ofNat, map_residue]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
  · rw [h]
  · rw [h, Finset.prod_comm]
    simp only [mul_neg, div_neg, ← neg_div, neg_sub]

theorem differences_degree (A D : ℤ[X]) : (differences A D).natDegree = (poles D).card ^ 2 := by
  let f (z w : ℂ) := X - C ((residue A D z - residue A D w) / (2 * Complex.I))
  have hm (z w : ℂ) : (f z w).Monic := monic_X_sub_C _
  have hg (z : ℂ) : (∏ w ∈ poles D, f z w).Monic :=
    monic_prod_of_monic _ _ (fun w _ => hm z w)
  have hd (z : ℂ) : (∏ w ∈ poles D, f z w).natDegree = (poles D).card := by
    rw [natDegree_prod_of_monic _ _ (fun w _ => hm z w)]
    simp [f]
  change (∏ z ∈ poles D, ∏ w ∈ poles D, f z w).natDegree = _
  rw [natDegree_prod_of_monic _ _ (fun z _ => hg z)]
  simp [hd, sq]

theorem conj_residue (A D : ℤ[X]) (z : ℂ) :
    conj (residue A D z) = residue A D (conj z) := by
  have he (P : ℤ[X]) : conj ((P.map (algebraMap ℤ ℂ)).eval z) =
      (P.map (algebraMap ℤ ℂ)).eval (conj z) := by
    rw [← eval_map_apply, Polynomial.map_map,
      RingHom.ext_int ((starRingEnd ℂ).comp (algebraMap ℤ ℂ)) (algebraMap ℤ ℂ)]
  simp only [residue, derivative_map, map_div₀, he]

theorem differences_root (A : ℤ[X]) {D : ℤ[X]} (hd : D ≠ 0)
    {z : ℂ} (hz : z ∈ poles D) :
    (differences A D).eval ((residue A D z).im : ℂ) = 0 := by
  unfold differences
  rw [eval_prod]
  apply Finset.prod_eq_zero hz
  rw [eval_prod]
  apply Finset.prod_eq_zero (poles_conj hd hz)
  rw [eval_sub, eval_X, eval_C, ← conj_residue, Complex.sub_conj]
  push_cast
  field_simp
  simp

end
end PlanarHgas.Newton
