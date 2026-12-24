import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-! Landau's bound and the heights of primitive divisors in Lemma 2.3. -/

namespace PlanarHgas.FactorHeight

open Polynomial

variable {P G : ℤ[X]} {τ : ℕ}

/-- The precise two-step form of Landau's bound, including the zero polynomial. -/
theorem landau_complex (f : ℂ[X]) (hc : ∀ i, ‖f.coeff i‖ ≤ (2 : ℝ) ^ τ) :
    f.mahlerMeasure ≤ √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) ∧
    √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) ≤ √((f.natDegree : ℝ) + 1) * 2 ^ τ := by
  refine ⟨f.mahlerMeasure_le_sqrt_sum_sq_norm_coeff, ?_⟩
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_⟩
  apply (f.support.sum_le_card_nsmul _ (((2 : ℝ) ^ τ) ^ 2) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hc i) _).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast f.card_supp_le_succ_natDegree)
    (sq_nonneg _)

/-- The coefficient bit bound gives the claimed Mahler measure estimate. -/
theorem landau (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) :
    (P.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ √((P.natDegree : ℝ) + 1) * 2 ^ τ := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have h (i : ℕ) : ‖(P.map (algebraMap ℤ ℂ)).coeff i‖ ≤ (2 : ℝ) ^ τ := by
    rw [coeff_map]
    change ‖(P.coeff i : ℂ)‖ ≤ _
    rw [Complex.norm_intCast]
    exact_mod_cast hc i
  obtain ⟨h₁, h₂⟩ := landau_complex _ h
  simpa only [natDegree_map_eq_of_injective hi] using h₁.trans h₂

/-- A primitive rational divisor already divides the original integer polynomial.
The dividend need not be primitive. -/
theorem primitive_dvd (hg : G.IsPrimitive)
    (hd : G.map (algebraMap ℤ ℚ) ∣ P.map (algebraMap ℤ ℚ)) : G ∣ P := by
  obtain ⟨f, hf⟩ := hd
  have h : f ∈ lifts (algebraMap ℤ ℚ) := by
    rw [← hg.map_mul_mem_lifts_iff, ← hf]
    exact (mem_lifts _).mpr ⟨P, rfl⟩
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp h
  refine ⟨Q, map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ) ?_⟩
  rw [Polynomial.map_mul, hf]

theorem mahler_le_of_dvd (hp : P ≠ 0) (hd : G ∣ P) :
    (G.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ (P.map (algebraMap ℤ ℂ)).mahlerMeasure := by
  obtain ⟨Q, rfl⟩ := hd
  rw [Polynomial.map_mul, mahlerMeasure_mul]
  exact le_mul_of_one_le_right (mahlerMeasure_nonneg _)
    (one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul hp))

/-- Monotonicity for primitive divisors over the rationals, as in Lemma 2.3. -/
theorem mahler_le_of_primitive (hp : P ≠ 0) (hg : G.IsPrimitive)
    (hd : G.map (algebraMap ℤ ℚ) ∣ P.map (algebraMap ℤ ℚ)) :
    (G.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ (P.map (algebraMap ℤ ℂ)).mahlerMeasure :=
  mahler_le_of_dvd hp (primitive_dvd hg hd)

/-- Each coefficient of a degree-n polynomial is bounded by 2ⁿ times its measure. -/
theorem coeff_le_mahler (f : ℂ[X]) (i : ℕ) :
    ‖f.coeff i‖ ≤ (2 : ℝ) ^ f.natDegree * f.mahlerMeasure := by
  apply (norm_coeff_le_choose_mul_mahlerMeasure i f).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ i)
    f.mahlerMeasure_nonneg

/-- Degree and measure control the height even when the cofactor is rational. -/
theorem bits_of_mahler (hd : G.natDegree ≤ P.natDegree)
    (hm : (G.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ (P.map (algebraMap ℤ ℂ)).mahlerMeasure)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) (i : ℕ) :
    |G.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * P.natDegree) := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hh : √((P.natDegree : ℝ) + 1) ≤ (2 : ℝ) ^ P.natDegree := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h : (P.natDegree : ℝ) + 1 ≤ (2 : ℝ) ^ P.natDegree :=
      by exact_mod_cast (Nat.lt_two_pow_self (n := P.natDegree))
    exact h.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  have hb := coeff_le_mahler (G.map (algebraMap ℤ ℂ)) i
  rw [coeff_map, natDegree_map_eq_of_injective hi] at hb
  change ‖(G.coeff i : ℂ)‖ ≤ _ at hb
  rw [Complex.norm_intCast] at hb
  have h : |(G.coeff i : ℝ)| ≤ (2 : ℝ) ^ (τ + 2 * P.natDegree) := by
    apply hb.trans
    calc
      _ ≤ 2 ^ P.natDegree * (2 ^ P.natDegree * (2 : ℝ) ^ τ) := by
        apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hd) _
          (mahlerMeasure_nonneg _) (by positivity)
        exact (hm.trans (landau hc)).trans
          (mul_le_mul_of_nonneg_right hh (by positivity))
      _ = _ := by rw [pow_add, pow_mul', sq]; ring
  exact_mod_cast h

/-- The bit size of any integral factor is at most the input bit size plus twice
the input degree. This includes both factors in a primitive square-free decomposition. -/
theorem factor_bits (hp : P ≠ 0) (hd : G ∣ P)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) (i : ℕ) :
    |G.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * P.natDegree) :=
  bits_of_mahler (natDegree_le_of_dvd hd hp) (mahler_le_of_dvd hp hd) hc i

end PlanarHgas.FactorHeight
