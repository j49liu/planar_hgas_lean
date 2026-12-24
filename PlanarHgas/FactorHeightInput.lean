import PlanarHgas.FactorHeightSystem
import PlanarHgas.HermiteInput

/-! Hermite reduction with coefficient bounds in the original input parameters.
Both unknown polynomials in the linear system are over ℚ. Choosing a primitive
square-free factor makes the entire coefficient matrix integral. -/

namespace PlanarHgas

open Polynomial

namespace FactorHeight

variable {A D : ℤ[X]} {τ : ℕ}

local notation "ℚ₀" => algebraMap ℤ ℚ

/-- Normalize a rational reduction to D = G B over ℤ with B primitive.
The primitive fraction and the reduced fraction are unchanged. -/
theorem integral_factors (hd : D ≠ 0) (ha : A.degree < D.degree) :
    ∃ (G B : ℤ[X]) (p r : ℚ[X]), B.IsPrimitive ∧
      Hermite.Reduction (A.map ℚ₀) (D.map ℚ₀) (G.map ℚ₀) (B.map ℚ₀) p r := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℚ
  have ha' : (A.map ℚ₀).degree < (D.map ℚ₀).degree := by
    simpa only [degree_map_eq_of_injective hi] using ha
  obtain ⟨g, b, p, r, h⟩ := Hermite.reduce ((Polynomial.map_ne_zero_iff hi).mpr hd) ha'
  obtain ⟨B, hb, hu⟩ := primitive_associate h.separable.ne_zero
  obtain ⟨u, he⟩ := hu.symm
  obtain ⟨c, hc, hu'⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hu', mul_comm] at he
  have hr := h.rescale hc.ne_zero
  rw [he] at hr
  have hdiv : B ∣ D := primitive_dvd hb (by rw [hr.factor]; exact dvd_mul_left _ _)
  obtain ⟨G, hg⟩ := hdiv
  have heq : C c⁻¹ * g = G.map ℚ₀ := by
    apply mul_right_cancel₀ hr.separable.ne_zero
    rw [← hr.factor, hg, Polynomial.map_mul, mul_comm]
  rw [heq] at hr
  exact ⟨G, B, _, _, hb, hr⟩

/-- A single determinant clears the reduced numerator. Multiplying the
primitive denominator by it gives a pair bounded by the original degree
and coefficient bit size. -/
theorem reduce_integer_bits (hd : D ≠ 0) (ha : A.degree < D.degree)
    (ca : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ) (cd : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) :
    ∃ (A₁ D₁ : ℤ[X]) (g p : ℚ[X]), Hermite.Reduction (A.map ℚ₀) (D.map ℚ₀)
      g (D₁.map ℚ₀) p (A₁.map ℚ₀) ∧
      (∀ i, |A₁.coeff i| ≤ (2 : ℤ) ^ reducedBits D.natDegree τ) ∧
      (∀ i, |D₁.coeff i| ≤ (2 : ℤ) ^ reducedBits D.natDegree τ) := by
  obtain ⟨G, B, p, r, hb, h⟩ := integral_factors hd ha
  have hdiv : B ∣ D := primitive_dvd hb (by rw [h.factor]; exact dvd_mul_left _ _)
  have ha' : A.natDegree ≤ D.natDegree := natDegree_le_natDegree ha.le
  obtain ⟨c, U, hc, hcb, hu, he⟩ := clear_reduced_numerator h hd ha' ca cd
  have hr := h.rescale (Int.cast_ne_zero.mpr hc : (c : ℚ) ≠ 0)
  have hb' : (C c * B).map ℚ₀ = C (c : ℚ) * B.map ℚ₀ := by
    rw [Polynomial.map_mul, map_C]; rfl
  rw [← he, ← hb'] at hr
  refine ⟨U, C c * B, _, _, hr, fun i => ?_, fun i => ?_⟩
  · exact (hu i).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _))
  · rw [coeff_C_mul, abs_mul, reducedBits, pow_add]
    exact mul_le_mul hcb (factor_bits hd hdiv cd i) (abs_nonneg _) (by positivity)

end FactorHeight

open FactorHeight

/-- Every valid rational integral input has a square-free representative
with the same value and polynomially bounded integer coefficients. -/
theorem IntegralInput.hermite_bits {q : IntegralInput} {τ : ℕ} (hv : q.valid)
    (ca : ∀ i, |q.A.coeff i| ≤ (2 : ℤ) ^ τ) (cd : ∀ i, |q.D.coeff i| ≤ (2 : ℤ) ^ τ) :
    ∃ p : IntegralInput, p.valid ∧ p.value = q.value ∧
      (p.D.map (algebraMap ℤ ℂ)).Separable ∧ (p.A = 0 ∨ 2 ≤ p.D.natDegree) ∧
      p.D.natDegree ≤ q.D.natDegree ∧
      (∀ i, |p.A.coeff i| ≤ (2 : ℤ) ^ reducedBits q.D.natDegree τ) ∧
      (∀ i, |p.D.coeff i| ≤ (2 : ℤ) ^ reducedBits q.D.natDegree τ) := by
  have hd : q.D ≠ 0 := fun he => hv.2 0 (by simp [den, he])
  have ha : q.A.degree < q.D.degree := by
    rcases hv.1 with h | h
    · rw [h, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hd)
    · exact degree_lt_degree (by omega)
  obtain ⟨A, D, g, p, h, ha', hd'⟩ := reduce_integer_bits hd ha ca cd
  have hr := h.extend ℝ
  have hi := FaithfulSMul.algebraMap_injective ℤ ℝ
  have hgap : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree := by
    simpa only [Polynomial.map_eq_zero_iff hi, natDegree_map_eq_of_injective hi] using
      hr.gap (IntegralInput.gap hv)
  have hle : D.natDegree ≤ q.D.natDegree := by
    have hdvd : D.map (algebraMap ℤ ℝ) ∣ q.D.map (algebraMap ℤ ℝ) := by
      rw [hr.factor]
      exact dvd_mul_left _ _
    simpa only [natDegree_map_eq_of_injective hi] using
      natDegree_le_of_dvd hdvd ((Polynomial.map_ne_zero_iff hi).mpr hd)
  refine ⟨⟨A,D⟩, ⟨hgap, ?_⟩, (hr.integral_eq (IntegralInput.gap hv) hv.2).symm,
    (h.extend ℂ).separable, hgap.imp_right (fun h => by change 2 ≤ D.natDegree; omega),
    hle, ha', hd'⟩
  intro t
  have ht := hv.2 t
  unfold den at ht
  rw [hr.factor, eval_mul] at ht
  exact right_ne_zero_of_mul ht

end PlanarHgas
