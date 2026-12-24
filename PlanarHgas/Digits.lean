import PlanarHgas.Widths
import Mathlib.Combinatorics.Colex

/- Exact output digits in the product comparison of §5. -/

namespace PlanarHgas.Counting

open Finset

private theorem sparse_testBit {α : Type} (s : Finset α) (p x : α → ℕ)
    (hinj : Set.InjOn p ↑s) (hx : ∀ i ∈ s, x i ≤ 1) (r : ℕ) :
    (∑ i ∈ s, x i * 2 ^ p i).testBit r = true ↔ ∃ i ∈ s, x i = 1 ∧ p i = r := by
  let t := s.filter (fun i => x i = 1)
  have hj : Set.InjOn p ↑t := by
    intro i hi j hj
    exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1
  have he : (∑ i ∈ s, x i * 2 ^ p i) = ∑ j ∈ t.image p, 2 ^ j := by
    rw [sum_image hj, sum_filter]
    apply sum_congr rfl
    intro i hi
    have := hx i hi
    rcases (show x i = 0 ∨ x i = 1 by omega) with h | h <;> simp [h]
  rw [he, ← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]
  simp only [mem_image, t, mem_filter, and_assoc]

variable {n k t : ℕ} {w : ℕ → ℕ}

theorem a_testBit (hk : 0 < k) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) (r : ℕ) :
    (a n k w).testBit r = true ↔ ∃ i ∈ Icc 1 n, w i = 1 ∧ k * sigma n i = r := by
  apply sparse_testBit _ (fun i => k * sigma n i) w _ hw
  intro i _ j _ hij
  exact (sigma_strictMono n).injective (Nat.eq_of_mul_eq_mul_left hk hij)

theorem e_testBit (n : ℕ) (hk : 0 < k) (r : ℕ) :
    (e n k).testBit r = true ↔ ∃ j ∈ Icc 1 n, k * (sigma n n - sigma n j) = r := by
  let p := fun j => k * (sigma n n - sigma n j)
  have inj : Set.InjOn p ↑(Icc 1 n) := by
    intro i hi j hj hij
    have hiL := (sigma_strictMono n).monotone (mem_Icc.mp hi).2
    have hjL := (sigma_strictMono n).monotone (mem_Icc.mp hj).2
    have he := Nat.eq_of_mul_eq_mul_left hk hij
    exact (sigma_strictMono n).injective (by omega)
  simpa [e, p] using sparse_testBit _ p (fun _ => 1) inj (fun _ _ => le_rfl) r

def highPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.2 < p.1)

theorem high_testBit (hk : 0 < k) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) (r : ℕ) :
    (high n k w).testBit r = true ↔
      ∃ p ∈ highPairs n, w p.1 = 1 ∧ position n k p = r := by
  apply sparse_testBit (highPairs n) (position n k) (fun p => w p.1)
  · intro p hp q hq heq
    obtain ⟨hp', hlt⟩ := mem_filter.mp hp
    obtain ⟨hi, hj⟩ := mem_product.mp hp'
    obtain ⟨hi', hj'⟩ := mem_product.mp (mem_filter.mp hq).1
    exact position_unique hk (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 (mem_Icc.mp hi').2
      (mem_Icc.mp hj').2 hlt.ne' heq
  · intro p hp
    exact hw p.1 (mem_product.mp (mem_filter.mp hp).1).1

/-- The first kL digits are ones, the next k encode t−1, and the higher digits copy inputs. -/
theorem b_testBit (ht : 0 < t) (htk : t < 2 ^ k)
    (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) (r : ℕ) :
    (b n k t w).testBit r = true ↔
      if r < k * sigma n n then True
      else if r < k * (sigma n n + 1) then (t - 1).testBit (r - k * sigma n n) = true
      else ∃ p ∈ highPairs n, w p.1 = 1 ∧ position n k p = r := by
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at htk
    omega
  have split : (b n k t w).testBit r =
      if r < k * (sigma n n + 1) then
        ((t - 1) * B n k + (B n k - 1)).testBit r
      else (high n k w).testBit r := by
    obtain ⟨q, hq⟩ := dvd_high n k w
    rw [b, Nat.add_assoc, hq, Nat.testBit_two_pow_mul_add q (threshold_block_lt ht htk n),
      Nat.testBit_two_pow_mul]
    split
    · rfl
    · rename_i h
      simp [Nat.le_of_not_lt h]
  rw [split]
  have hl : k * sigma n n ≤ k * (sigma n n + 1) := Nat.mul_le_mul_left k (Nat.le_succ _)
  by_cases hu : r < k * (sigma n n + 1)
  · have hlow : 2 ^ (k * sigma n n) - 1 < 2 ^ (k * sigma n n) := by
      have h := Nat.two_pow_pos (k * sigma n n)
      omega
    rw [if_pos hu, if_pos hu, B, Nat.mul_comm (t - 1), Nat.testBit_two_pow_mul_add _ hlow,
      Nat.testBit_two_pow_sub_one]
    by_cases hr : r < k * sigma n n <;> simp [hr]
  · have hr : ¬r < k * sigma n n := by omega
    rw [if_neg hu, if_neg hr, if_neg hu]
    exact high_testBit hk hw r

end PlanarHgas.Counting
