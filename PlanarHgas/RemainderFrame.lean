import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Defs

/-!
# Cofactors of consecutive Euclidean remainders

In a pair `P,Q` obtained from `A,B`, write `U,T` for their cofactors of
`B` modulo `A`. The determinant `P*T-U*Q` stays equal to `A` up to sign.
Together with the degree identity this makes the coefficient system
for the normalized remainder injective.
-/

namespace PlanarHgas.Remainder

open Polynomial

variable {A B P Q U T : ℚ[X]}

structure Frame (A B P Q U T : ℚ[X]) : Prop where
  left : A ∣ P - U*B
  right : A ∣ Q - T*B
  det : P*T - U*Q = A ∨ P*T - U*Q = -A
  input : A ≠ 0
  first : P ≠ 0
  pivot : T ≠ 0
  order : Q.degree ≤ P.degree
  base : (U = 0 ∧ T = 1 ∧ Q = B) ∨ Q.degree < P.degree
  prior : U.degree ≤ T.degree
  balance : T.natDegree + P.natDegree = A.natDegree

theorem initial (ha : A ≠ 0) (hb : B.degree ≤ A.degree) : Frame A B A B 0 1 where
  left := by simp
  right := by simp
  det := Or.inl (by simp)
  input := ha
  first := ha
  pivot := one_ne_zero
  order := hb
  base := Or.inl ⟨rfl, rfl, rfl⟩
  prior := by simp
  balance := by simp

namespace Frame

variable (h : Frame A B P Q U T)

include h

theorem neg_right (hlt : Q.degree < P.degree) : Frame A B P (-Q) U (-T) where
  left := h.left
  right := by rw [show -Q - -T*B = -(Q-T*B) by ring, dvd_neg]; exact h.right
  det := by
    rcases h.det with hd | hd
    · exact Or.inr (by rw [← hd]; ring)
    · exact Or.inl (by linear_combination -hd)
  input := h.input
  first := h.first
  pivot := neg_ne_zero.mpr h.pivot
  order := by simpa using h.order
  base := Or.inr (by simpa using hlt)
  prior := by simpa using h.prior
  balance := by simpa using h.balance

omit h in
private theorem quotient_degree (hq : Q ≠ 0) :
    (P/Q).natDegree = P.natDegree - Q.natDegree := by
  rw [div_def, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq)),
    natDegree_divByMonic P (monic_mul_leadingCoeff_inv hq)]
  exact congrArg (P.natDegree - ·) (natDegree_eq_of_degree_eq (degree_mul_leadingCoeff_inv Q hq))

private theorem pivot_degree (hq : Q ≠ 0) :
    U.degree < ((P/Q)*T).degree ∧
      ((P/Q)*T).natDegree + Q.natDegree = A.natDegree := by
  have hd : P/Q ≠ 0 := leadingCoeff_ne_zero.mp (by
    rw [leadingCoeff_div h.order]
    exact div_ne_zero (leadingCoeff_ne_zero.mpr h.first) (leadingCoeff_ne_zero.mpr hq))
  have ht := mul_ne_zero hd h.pivot
  have he : ((P/Q)*T).natDegree = P.natDegree - Q.natDegree + T.natDegree := by
    rw [natDegree_mul hd h.pivot, quotient_degree hq]
  constructor
  · rcases h.base with h0 | hlt
    · rw [h0.1, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr ht)
    · apply h.prior.trans_lt
      apply degree_lt_degree
      have := natDegree_lt_natDegree hq hlt
      omega
  · have := natDegree_le_natDegree h.order
    have := h.balance
    omega

theorem next (hq : Q ≠ 0) : Frame A B Q (P % Q) T (U - (P/Q)*T) := by
  obtain ⟨hlt,hdeg⟩ := h.pivot_degree hq
  have he := degree_sub_eq_right_of_degree_lt hlt
  have hn := natDegree_eq_of_degree_eq he
  refine ⟨h.right, ?_, ?_, h.input, hq, ?_, (degree_mod_lt P hq).le,
    Or.inr (degree_mod_lt P hq), ?_, by rw [hn, hdeg]⟩
  · rw [EuclideanDomain.mod_eq_sub_mul_div,
      show P - Q*(P/Q) - (U - (P/Q)*T)*B = P - U*B - (P/Q)*(Q-T*B) by ring]
    exact dvd_sub h.left (dvd_mul_of_dvd_right h.right _)
  · rw [EuclideanDomain.mod_eq_sub_mul_div]
    rcases h.det with hd | hd
    · exact Or.inr (by rw [← hd]; ring)
    · exact Or.inl (by linear_combination -hd)
  · exact degree_ne_bot.mp (by rw [he]; exact (bot_lt_of_lt hlt).ne')
  · have ht := degree_ne_bot.mp (bot_lt_of_lt hlt).ne'
    rw [he, degree_eq_natDegree h.pivot, degree_eq_natDegree ht]
    exact_mod_cast (show T.natDegree ≤ ((P/Q)*T).natDegree by
      have := h.balance
      have := natDegree_le_natDegree h.order
      omega)

theorem next_pivot_lc (hq : Q ≠ 0) :
    (U - (P/Q)*T).leadingCoeff = -(P.leadingCoeff / (Q.leadingCoeff / T.leadingCoeff)) := by
  rw [leadingCoeff_sub_of_degree_lt' (h.pivot_degree hq).1, leadingCoeff_mul, leadingCoeff_div h.order]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private theorem low_mul {V : ℚ[X]} (hv : V.degree < P.degree) :
    (T*V).degree < A.degree := by
  by_cases hz : V = 0
  · rw [hz, mul_zero, degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr h.input)
  apply degree_lt_degree
  rw [natDegree_mul h.pivot hz, ← h.balance]
  exact Nat.add_lt_add_left (natDegree_lt_natDegree hz hv) _

/-- No nonzero pair can have both a smaller cofactor and a remainder of
degree below that of the preceding divisor. -/
theorem unique_low {Y Z : ℚ[X]} (hy : Y.degree < T.degree) (hz : Z.degree < P.degree)
    (hv : A ∣ Z - Y*B) : Y = 0 ∧ Z = 0 := by
  have hdiv : A ∣ T*Z - Y*Q := by
    rw [show T*Z - Y*Q = T*(Z - Y*B) - Y*(Q-T*B) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right h.right _)
  have hsmall : (Y*Q).degree < A.degree := by
    by_cases he : Y = 0
    · rw [he, zero_mul, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr h.input)
    apply degree_lt_degree
    rw [← h.balance]
    exact natDegree_mul_le.trans_lt
      (Nat.add_lt_add_of_lt_of_le (natDegree_lt_natDegree he hy) (natDegree_le_natDegree h.order))
  have he := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdiv
    ((degree_sub_le _ _).trans_lt (max_lt (h.low_mul hz) hsmall)))
  have he' : A ∣ P*Y - U*Z := by
    rw [show P*Y - U*Z = Y*(P-U*B) - U*(Z-Y*B) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h.left _) (dvd_mul_of_dvd_right hv _)
  obtain ⟨F,hF⟩ := he'
  have hu : Y * (P*T-U*Q) = T * (A*F) := by
    rw [← hF]
    linear_combination U * he
  have hd : T ∣ Y := by
    rcases h.det with hdet | hdet
    · exact ⟨F, mul_left_cancel₀ h.input (by rw [hdet] at hu; linear_combination hu)⟩
    · exact ⟨-F, mul_left_cancel₀ h.input (by rw [hdet] at hu; linear_combination -hu)⟩
  have hY := eq_zero_of_dvd_of_degree_lt hd hy
  rw [hY, zero_mul] at he
  exact ⟨hY, (mul_eq_zero.mp he).resolve_left h.pivot⟩

end Frame
end PlanarHgas.Remainder
