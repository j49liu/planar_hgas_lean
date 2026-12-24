import PlanarHgas.HermiteInteger
import PlanarHgas.AlgSum

/-! Hermite reduction for valid integer instances of INTSIGN. -/

namespace PlanarHgas

open Polynomial

/-- A valid input has a valid square-free representative with the same
integral. A denominator of degree below two forces a zero numerator. -/
theorem IntegralInput.hermite {q : IntegralInput} (hv : q.valid) :
    ∃ p : IntegralInput, p.valid ∧ p.value = q.value ∧
      (p.D.map (algebraMap ℤ ℂ)).Separable ∧ (p.A = 0 ∨ 2 ≤ p.D.natDegree) ∧
      p.D.natDegree ≤ q.D.natDegree := by
  have hd : q.D ≠ 0 := fun he => hv.2 0 (by simp [den, he])
  have ha : q.A.degree < q.D.degree := by
    rcases hv.1 with h | h
    · rw [h, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hd)
    · exact degree_lt_degree (by omega)
  obtain ⟨A, D, G, P, h⟩ := Hermite.reduce_integer hd ha
  have hr := h.extend ℝ
  have hinj := FaithfulSMul.algebraMap_injective ℤ ℝ
  have hgap : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree := by
    simpa only [Polynomial.map_eq_zero_iff hinj, natDegree_map_eq_of_injective hinj] using
      hr.gap (IntegralInput.gap hv)
  have hle : D.natDegree ≤ q.D.natDegree := by
    have hdvd : D.map (algebraMap ℤ ℝ) ∣ q.D.map (algebraMap ℤ ℝ) := by
      rw [hr.factor]
      exact dvd_mul_left _ _
    simpa only [natDegree_map_eq_of_injective hinj] using
      natDegree_le_of_dvd hdvd ((Polynomial.map_ne_zero_iff hinj).mpr hd)
  refine ⟨⟨A,D⟩, ⟨hgap, ?_⟩, (hr.integral_eq (IntegralInput.gap hv) hv.2).symm,
    (h.extend ℂ).separable, hgap.imp_right (fun h => by change 2 ≤ D.natDegree; omega), hle⟩
  intro t
  have ht := hv.2 t
  unfold den at ht
  rw [hr.factor, eval_mul] at ht
  exact right_ne_zero_of_mul ht

end PlanarHgas
