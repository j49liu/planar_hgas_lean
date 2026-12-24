import PlanarHgas.FactorHeight

/-! Primitive square-free parts of integer polynomials for root labels. -/

namespace PlanarHgas.FactorHeight

open Polynomial

variable {P : ℤ[X]} {τ : ℕ}

open scoped nonZeroDivisors

/-- Clearing denominators and removing the content preserves the rational
polynomial up to a nonzero scalar. -/
theorem primitive_associate {f : ℚ[X]} (hf : f ≠ 0) :
    ∃ B : ℤ[X], B.IsPrimitive ∧ Associated (B.map (algebraMap ℤ ℚ)) f := by
  let A := IsLocalization.integerNormalization ℤ⁰ f
  have ha : A ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hf
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ f
  have hu (c : ℤ) (hc : c ≠ 0) : IsUnit (C (algebraMap ℤ ℚ c)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hc))
  refine ⟨A.primPart, A.isPrimitive_primPart, Associated.trans (y := A.map (algebraMap ℤ ℚ)) ?_ ?_⟩
  · conv_rhs => rw [A.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
    exact associated_unit_mul_right _ _ (hu _ (mt content_eq_zero_iff.mp ha))
  · rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
    rw [show A.map (algebraMap ℤ ℚ) = _ from he]
    exact associated_unit_mul_left _ _ (hu b (nonZeroDivisors.ne_zero hb))

/-- The divisibility conditions characterize a square-free part up to sign
and preserve its roots in all characteristic-zero fields. -/
structure SquarefreePart (P B : ℤ[X]) : Prop where
  primitive : B.IsPrimitive
  divides : B ∣ P
  separable : (B.map (algebraMap ℤ ℚ)).Separable
  cover : ∃ k : ℕ, P.map (algebraMap ℤ ℚ) ∣ (B.map (algebraMap ℤ ℚ)) ^ k

theorem exists_squarefree_part (hp : P ≠ 0) : ∃ B : ℤ[X], SquarefreePart P B := by
  have hq := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr hp
  obtain ⟨f, k, hf, hdiv, hpow⟩ := exists_squarefree_dvd_pow_of_ne_zero hq
  obtain ⟨B, hb, hu⟩ := primitive_associate hf.ne_zero
  exact ⟨B, hb, primitive_dvd hb (hu.dvd.trans hdiv),
    PerfectField.separable_iff_squarefree.mpr (hu.squarefree_iff.mpr hf),
    k, hpow.trans (pow_dvd_pow_of_dvd hu.symm.dvd k)⟩

namespace SquarefreePart

variable {B : ℤ[X]} (h : SquarefreePart P B)
include h

theorem squarefree : Squarefree B := by
  intro Q hq
  have hou := isPrimitive_of_dvd h.primitive ((dvd_mul_right Q Q).trans hq)
  apply (hou.isUnit_iff_isUnit_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr
  apply (PerfectField.separable_iff_squarefree.mp h.separable)
  rw [← Polynomial.map_mul]
  exact Polynomial.map_dvd _ hq

theorem dvd_of_cover {A : ℤ[X]} {k : ℕ}
    (hk : P.map (algebraMap ℤ ℚ) ∣ A.map (algebraMap ℤ ℚ) ^ k) : B ∣ A := by
  apply primitive_dvd h.primitive
  apply (PerfectField.separable_iff_squarefree.mp h.separable).isRadical k
  exact (Polynomial.map_dvd _ h.divides).trans hk

theorem associated {A : ℤ[X]} (ha : SquarefreePart P A) : Associated B A := by
  obtain ⟨_, hk⟩ := h.cover
  obtain ⟨_, hl⟩ := ha.cover
  exact dvd_dvd_iff_associated.mp ⟨h.dvd_of_cover hl, ha.dvd_of_cover hk⟩

theorem separable_map (K : Type*) [Field K] [CharZero K] :
    (B.map (algebraMap ℤ K)).Separable := by
  have hh := h.separable.map (f := algebraMap ℚ K)
  rwa [map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ K] at hh

theorem same_roots {K : Type*} [Field K] [CharZero K] (x : K) :
    (B.map (algebraMap ℤ K)).eval x = 0 ↔ (P.map (algebraMap ℤ K)).eval x = 0 := by
  constructor
  · exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ h.divides)
  · intro hx
    obtain ⟨k, hk⟩ := h.cover
    have hh := Polynomial.map_dvd (algebraMap ℚ K) hk
    rw [Polynomial.map_pow, map_map, map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ K] at hh
    have he := eval_eq_zero_of_dvd_of_eval_eq_zero hh hx
    rw [eval_pow] at he
    exact by_contra fun hn => pow_ne_zero k hn he

theorem degree_le (hp : P ≠ 0) : B.natDegree ≤ P.natDegree :=
  natDegree_le_of_dvd h.divides hp

theorem coeff_bits (hp : P ≠ 0) (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) (i : ℕ) :
    |B.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * P.natDegree) :=
  factor_bits hp h.divides hc i

end SquarefreePart

/-- A primitive square-free part has the same complex roots as the original
polynomial and needs at most τ + 2n bits per coefficient. -/
theorem exists_squarefree_part_bits (hp : P ≠ 0) (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) :
    ∃ B : ℤ[X], B.IsPrimitive ∧ Squarefree B ∧ B ∣ P ∧ B.natDegree ≤ P.natDegree ∧
      (B.map (algebraMap ℤ ℂ)).Separable ∧
      (∀ z : ℂ, (B.map (algebraMap ℤ ℂ)).eval z = 0 ↔ (P.map (algebraMap ℤ ℂ)).eval z = 0) ∧
      ∀ i, |B.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * P.natDegree) := by
  obtain ⟨B, h⟩ := exists_squarefree_part hp
  exact ⟨B, h.primitive, h.squarefree, h.divides, h.degree_le hp, h.separable_map ℂ,
    h.same_roots, h.coeff_bits hp hc⟩

end PlanarHgas.FactorHeight
