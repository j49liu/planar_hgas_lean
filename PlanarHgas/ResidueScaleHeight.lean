import PlanarHgas.DenseResidues
import PlanarHgas.NewtonSize
import Mathlib.Analysis.Complex.IsIntegral

/-!
# An integer scale for the ordered residue differences

Each embedding fixes the product of the scaled derivatives because it
permutes the poles. The product is an algebraic integer, hence an ordinary
integer. Twice this integer clears the extra denominator in each difference.
-/

namespace PlanarHgas.Newton

open Polynomial AlgebraicPoles

variable {A D : ℤ[X]} {τ : ℕ}

theorem integer_of_integral_rat {q : ℚ} (hq : IsIntegral ℤ (q : ℂ)) :
    ∃ m : ℤ, (m : ℂ) = (q : ℂ) := by
  have hi : IsIntegral ℤ q := IsIntegral.tower_bot (algebraMap ℚ ℂ).injective hq
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨m, ?_⟩
  rw [← hm, algebraMap_int_eq, eq_intCast, Rat.cast_intCast]

private theorem scale_integral (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hn : 2 ≤ D.natDegree) : IsIntegral ℤ (scale D) := by
  have hc : 0 < (poles D).card := by rw [poles_card hs]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hc
  have he : (D.map (algebraMap ℤ ℂ)).eval z = 0 :=
    (mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have hd : (D.map (algebraMap ℤ ℂ)).derivative.eval z ≠ 0 := by
    rw [← coe_aeval_eq_eval]
    exact hs.aeval_derivative_ne_zero (by rw [coe_aeval_eq_eval]; exact he)
  have h := scaled_integral (A := D.derivative) hs (natDegree_derivative_lt (by omega)) z hz
  rw [residue, ← derivative_map, div_self hd, mul_one] at h
  exact h

theorem scale_integer (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hn : 2 ≤ D.natDegree) : ∃ m : ℤ, (m : ℂ) = scale D := by
  letI : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have hall (σ : K →ₐ[ℚ] ℂ) : σ (scaleK D) ∈ ({scale D} : Finset ℂ) := by
    rw [map_scale, Finset.mem_singleton]
  have hl := conjugate_degree hall
  rw [Finset.card_singleton] at hl
  have hg := minpoly.natDegree_pos (A := ℚ) (Algebra.IsIntegral.isIntegral (scaleK D))
  obtain ⟨q,hq⟩ := minpoly.natDegree_eq_one_iff.mp (Nat.le_antisymm hl hg)
  have he : (q : ℂ) = scale D := by
    rw [← map_scale incl, ← hq, AlgHom.commutes, eq_ratCast]
  have hi := scale_integral hs hn
  rw [← he] at hi
  exact he ▸ integer_of_integral_rat hi

/-- One bit covers the factor two and the sum of the two residue magnitudes. -/
def differenceBits (n τ : ℕ) := (n + 1)^3 * (τ + τ + 2) + 1

theorem difference_scale (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (ha : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ) (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) :
    ∃ b : ℤ, b ≠ 0 ∧ |b| ≤ (2 : ℤ)^differenceBits D.natDegree τ ∧
      ∀ z ∈ poles D, ∀ w ∈ poles D,
        let x := (b : ℂ) * ((residue A D z - residue A D w) / (2 * Complex.I))
        IsIntegral ℤ x ∧ ‖x‖ ≤ (2 : ℝ)^differenceBits D.natDegree τ := by
  rcases ha with rfl | ha
  · refine ⟨1, one_ne_zero, ?_, fun z _ w _ => ?_⟩
    · rw [abs_one]
      exact one_le_pow₀ (by norm_num)
    · simp [residue, isIntegral_zero]
  have hn : 2 ≤ D.natDegree := by omega
  have hg : A.natDegree < D.natDegree := by omega
  obtain ⟨m, hm⟩ := scale_integer hs hn
  have hm' : m ≠ 0 := by
    intro h
    exact scale_nonzero hs (by rw [← hm, h, Int.cast_zero])
  let t := (D.natDegree + 1)^3 * (τ + τ + 2)
  have ht : sumBits D.natDegree τ τ ≤ t := sumBits_bound _ _ _
  have hu : ‖scale D‖ ≤ (2 : ℝ)^t := by
    apply (scale_bound hn hs hcD).trans
    exact pow_le_pow_right₀ (by norm_num) ((show scaleBits D.natDegree τ ≤
      sumBits D.natDegree τ τ by unfold sumBits; omega).trans ht)
  have hb (z : ℂ) (hz : z ∈ poles D) : ‖scale D * residue A D z‖ ≤ (2 : ℝ)^t := by
    have h := scaled_subset_bound hn hs hg hcD hcA {z} (Finset.singleton_subset_iff.mpr hz)
    rw [Finset.sum_singleton] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) ht)
  refine ⟨2*m, mul_ne_zero (by decide) hm', ?_, fun z hz w hw => ?_⟩
  · rw [← hm, Complex.norm_intCast] at hu
    have h : |m| ≤ (2 : ℤ)^t := by exact_mod_cast hu
    rw [abs_mul, abs_of_pos (by decide : (0:ℤ) < 2), differenceBits, pow_succ']
    exact mul_le_mul_of_nonneg_left h (by decide)
  · have he : ((2*m : ℤ) : ℂ) * ((residue A D z - residue A D w) / (2 * Complex.I)) =
        (scale D * residue A D z - scale D * residue A D w) * -Complex.I := by
      rw [Int.cast_mul, Int.cast_ofNat, hm]
      field_simp
      ring_nf
      simp [Complex.I_sq, sub_eq_add_neg]
    dsimp only
    rw [he]
    refine ⟨((scaled_integral hs hg z hz).sub (scaled_integral hs hg w hw)).mul
      Complex.isIntegral_int_I.neg, ?_⟩
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one, differenceBits, pow_succ]
    exact (norm_sub_le _ _).trans ((add_le_add (hb z hz) (hb w hw)).trans_eq (mul_two _).symm)

end PlanarHgas.Newton
