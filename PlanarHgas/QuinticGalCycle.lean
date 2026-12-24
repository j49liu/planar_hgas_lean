import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Frobenius on the five roots of the quintic modulo two. -/

namespace PlanarHgas.Quintic

open Equiv Equiv.Perm

/-- The five points are partitioned into orbits of length two or three.
The cube of the permutation exchanges the two points in the shorter orbit. -/
theorem cycle_type_of_periods {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 5) (σ : Perm α) (hmove : ∀ x, σ x ≠ x)
    (hper : ∀ x, (σ ^ 2) x = x ∨ (σ ^ 3) x = x) :
    σ.cycleType = {2, 3} ∧ (σ ^ 3).IsSwap := by
  have h6 : σ ^ 6 = 1 := by
    ext x
    rcases hper x with h | h
    · rw [show 6 = 2 + (2 + 2) by decide, pow_add, pow_add, mul_apply, mul_apply, h, h, h,
        one_apply]
    · rw [show 6 = 3 + 3 by decide, pow_add, mul_apply, h, h, one_apply]
  have hd : (σ ^ 3).Disjoint (σ ^ 4) := by
    intro x
    rcases hper x with h | h
    · right
      rw [show 4 = 2 + 2 by decide, pow_add, mul_apply, h, h]
    · exact Or.inl h
  -- The two powers isolate the orbits of length two and three.
  have hprod : σ ^ 3 * σ ^ 4 = σ := by
    rw [← pow_add, show 3 + 4 = 6 + 1 by decide, pow_succ, h6, one_mul]
  have h2 : (σ ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact h6
  have h3 : (σ ^ 4) ^ 3 = 1 := by
    rw [← pow_mul, show 4 * 3 = 6 * 2 by decide, pow_mul, h6, one_pow]
  have hs : σ.support = Finset.univ := by ext x; simp [hmove]
  have ht := hd.cycleType_mul
  rw [hprod, cycleType_of_pow_prime_eq_one h2, cycleType_of_pow_prime_eq_one h3] at ht
  have hsum := σ.sum_cycleType
  rw [hs, Finset.card_univ, hcard, ht, Multiset.sum_add, Multiset.sum_replicate,
    Multiset.sum_replicate, smul_eq_mul, smul_eq_mul] at hsum
  have hc2 : (σ ^ 3).cycleType.card = 1 := by omega
  have hc3 : (σ ^ 4).cycleType.card = 1 := by omega
  constructor
  · rw [ht, hc2, hc3]
    simp
  · rw [isSwap_iff_cycleType, cycleType_of_pow_prime_eq_one h2, hc2]
    simp

end PlanarHgas.Quintic
