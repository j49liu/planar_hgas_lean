import PlanarHgas.AlgebraicFractions
import PlanarHgas.Residue
import PlanarHgas.RootRealization

/-! The possible line integrals of proper rational functions over the
rationals are exactly π times the real algebraic numbers. -/
namespace PlanarHgas
open Complex Polynomial

theorem algebraic_im {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ z.im := by
  have hi : IsAlgebraic ℚ I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [I_sq]
    exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  have hconj : IsAlgebraic ℚ ((starRingEnd ℂ) z) :=
    hz.algHom (conjAe.toAlgHom.restrictScalars ℚ)
  have he : (z.im : ℂ) = (z - (starRingEnd ℂ) z) / (2 * I) := by
    rw [sub_conj]
    push_cast
    field_simp
  apply (isAlgebraic_algebraMap_iff (R := ℚ) (algebraMap ℝ ℂ).injective).mp
  change IsAlgebraic ℚ (z.im : ℂ)
  rw [he, ← mem_algebraicClosure_iff]
  exact div_mem (sub_mem (mem_algebraicClosure_iff.mpr hz) (mem_algebraicClosure_iff.mpr hconj))
    (mul_mem (by exact_mod_cast natCast_mem (algebraicClosure ℚ ℂ) 2)
      (mem_algebraicClosure_iff.mpr hi))

/-- The upper-half-plane imaginary parts are real algebraic summands.
Repeated roots are allowed in the original denominator. -/
theorem integral_algebraic_sum {A D : ℚ[X]} (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    let J := ∫ t : ℝ, (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t
    ∃ (s : Finset ℂ) (β : ℂ → ℝ), (∀ z ∈ s, IsAlgebraic ℚ (β z)) ∧
      J = -2 * Real.pi * ∑ z ∈ s, β z ∧ (0 < J ↔ ∑ z ∈ s, β z < 0) := by
  intro J
  have hd : D ≠ 0 := fun e => hne 0 (by simp [e])
  have gap : A.map (algebraMap ℚ ℝ) = 0 ∨
      (A.map (algebraMap ℚ ℝ)).natDegree + 2 ≤ (D.map (algebraMap ℚ ℝ)).natDegree := by
    rcases h with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simpa only [natDegree_map] using h)
  obtain ⟨s,n,c,hz,hn,hc,hs,he⟩ := algebraic_fractions hd h hne
  have hint := (intsign_field gap hne).2.1
  have eq := (integral_of_fractions s id n c hz hn hs hint he).2.2
  simp only [id_eq, Complex.im_sum] at eq
  refine ⟨s.filter (fun z => 0 < z.im), fun z => (c z 0).im,
    fun z h => algebraic_im (hc z (Finset.mem_filter.mp h).1), eq, ?_⟩
  dsimp only [J]
  rw [eq, neg_mul, neg_mul, neg_pos]
  have hp := mul_pos zero_lt_two Real.pi_pos
  exact ⟨fun h => neg_of_mul_neg_right h hp.le, mul_neg_of_pos_of_neg hp⟩

/-- A converse to the isolated-root construction, with no effective
claim on how an algebraic representation is found. -/
theorem realized_iff_algebraic (x : ℝ) : Realized x ↔ IsAlgebraic ℚ x := by
  refine ⟨?_, algebraic_realized⟩
  rintro ⟨A,D,h,hn,he⟩
  obtain ⟨s,β,hβ,hi,_⟩ := integral_algebraic_sum (A := A) (D := D) (Or.inr h)
    (fun t => (hn t).ne')
  have hx : x = -2 * ∑ z ∈ s, β z := by
    apply mul_left_cancel₀ Real.pi_pos.ne'
    rw [← he, hi]
    ring
  rw [hx, ← mem_algebraicClosure_iff]
  apply mul_mem (neg_mem (by exact_mod_cast natCast_mem (algebraicClosure ℚ ℝ) 2))
  exact sum_mem fun z hz => mem_algebraicClosure_iff.mpr (hβ z hz)

end PlanarHgas
