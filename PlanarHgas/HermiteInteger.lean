import PlanarHgas.HermiteIntegral
import Mathlib.RingTheory.Localization.Integral

/-! Clearing the coefficient denominators in Lemma 6.2. -/

namespace PlanarHgas.Hermite

open Polynomial

section Scaling

variable {K : Type*} [Field K] {A D G B P R : K[X]}

-- Multiplying R and B by c and dividing P and G by c preserves both
-- fractions and the exact factorization D = G B.
theorem Reduction.rescale (h : Reduction A D G B P R) {c : K} (hc : c ≠ 0) :
    Reduction A D (C c⁻¹ * G) (C c * B) (C c⁻¹ * P) (C c * R) := by
  have hi : C c⁻¹ * C c = (1 : K[X]) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hu : IsUnit (C c) := isUnit_C.mpr hc.isUnit
  refine ⟨?_, ?_, Polynomial.Separable.unit_mul hu h.separable, ?_, ?_, ?_, ?_⟩
  · rw [h.factor, mul_mul_mul_comm, hi, one_mul]
  · obtain ⟨n, hn⟩ := h.cover
    exact ⟨n, by rw [mul_pow]; exact dvd_mul_of_dvd_right hn _⟩
  · rw [degree_C_mul (inv_ne_zero hc), degree_C_mul (inv_ne_zero hc)]
    exact h.primitive
  · rw [degree_C_mul hc, degree_C_mul hc]
    exact h.proper
  · rw [derivative_C_mul, derivative_C_mul, mul_left_comm A, h.identity]
    conv_lhs => rw [← one_mul (C c⁻¹ * _), ← hi]
    ring
  · intro ha
    rcases h.gap ha with rfl | hr
    · exact Or.inl (mul_zero _)
    · exact Or.inr (by rw [natDegree_C_mul hc, natDegree_C_mul hc]; exact hr)

end Scaling

private theorem clear_one (P : ℚ[X]) :
    ∃ (Q : ℤ[X]) (b : ℤ), b ≠ 0 ∧ Q.map (algebraMap ℤ ℚ) = C (b : ℚ) * P := by
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  refine ⟨_, b, nonZeroDivisors.ne_zero hb, he.trans ?_⟩
  erw [zsmul_eq_mul]
  rw [map_intCast]

variable {A D : ℤ[X]}

/-- With integer inputs, the reduced numerator and denominator may be
chosen integral. The primitive P/G is still defined over the rationals. -/
theorem reduce_integer (hd : D ≠ 0) (ha : A.degree < D.degree) :
    ∃ (A₁ D₁ : ℤ[X]) (G P : ℚ[X]), Reduction (A.map (algebraMap ℤ ℚ))
      (D.map (algebraMap ℤ ℚ)) G (D₁.map (algebraMap ℤ ℚ)) P (A₁.map (algebraMap ℤ ℚ)) := by
  have hinj := FaithfulSMul.algebraMap_injective ℤ ℚ
  have hdeg : (A.map (algebraMap ℤ ℚ)).degree < (D.map (algebraMap ℤ ℚ)).degree := by
    simpa only [degree_map_eq_of_injective hinj] using ha
  obtain ⟨G, B, P, R, h⟩ := reduce ((Polynomial.map_ne_zero_iff hinj).mpr hd) hdeg
  obtain ⟨U, u, hu, hU⟩ := clear_one R
  obtain ⟨V, v, hv, hV⟩ := clear_one B
  have hc : (u : ℚ) * v ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hu) (Int.cast_ne_zero.mpr hv)
  refine ⟨C v * U, C u * V, C ((u : ℚ) * v)⁻¹ * G, C ((u : ℚ) * v)⁻¹ * P, ?_⟩
  have hA : (C v * U).map (algebraMap ℤ ℚ) = C ((u : ℚ) * v) * R := by
    rw [Polynomial.map_mul, Polynomial.map_C, hU, ← mul_assoc, ← map_mul,
      mul_comm (algebraMap ℤ ℚ v)]
    rfl
  have hB : (C u * V).map (algebraMap ℤ ℚ) = C ((u : ℚ) * v) * B := by
    rw [Polynomial.map_mul, Polynomial.map_C, hV, ← mul_assoc, ← map_mul]
    rfl
  rw [hA, hB]
  exact h.rescale hc

variable {A₁ D₁ : ℤ[X]} {G P : ℚ[X]}

theorem Reduction.extend (h : Reduction (A.map (algebraMap ℤ ℚ))
    (D.map (algebraMap ℤ ℚ)) G (D₁.map (algebraMap ℤ ℚ)) P (A₁.map (algebraMap ℤ ℚ)))
    (L : Type*) [Field L] [CharZero L] : Reduction (A.map (algebraMap ℤ L))
      (D.map (algebraMap ℤ L)) (G.map (algebraMap ℚ L)) (D₁.map (algebraMap ℤ L))
      (P.map (algebraMap ℚ L)) (A₁.map (algebraMap ℤ L)) := by
  simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ L] using
    h.map (algebraMap ℚ L)

end PlanarHgas.Hermite
