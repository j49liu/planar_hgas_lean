import PlanarHgas.Counting
import Mathlib.Combinatorics.Colex

/- Bit positions of the two squares used to construct v in §9. -/

namespace PlanarHgas.Counting

open Finset

/-- Index each unordered pair by its increasing representative, allowing equality. -/
def squarePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter (fun p => p.1 ≤ p.2)

/-- Doubling a cross term moves its bit one position to the left. -/
def squarePosition (k : ℕ) (f : ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  k * (f p.1 + f p.2) + if p.1 = p.2 then 0 else 1

variable {n k : ℕ} {w f : ℕ → ℕ}

private theorem pair_products (n : ℕ) (x : ℕ → ℕ) :
    (∑ i ∈ Icc 1 n, x i) ^ 2 =
      ∑ p ∈ squarePairs n, x p.1 * x p.2 * (if p.1 = p.2 then 1 else 2) := by
  let s := Icc 1 n
  let term := fun p : ℕ × ℕ => x p.1 * x p.2
  have swap : (∑ p ∈ s ×ˢ s with ¬p.1 ≤ p.2, term p) =
      ∑ p ∈ s ×ˢ s with p.1 < p.2, term p := by
    rw [sum_filter, sum_filter, sum_product, sum_product, sum_comm]
    simp [term, Nat.mul_comm]
  have expand : (∑ i ∈ Icc 1 n, x i) ^ 2 = ∑ p ∈ s ×ˢ s, term p := by
    rw [pow_two, sum_mul_sum, sum_product]
  rw [expand, ← sum_filter_add_sum_filter_not _ (fun p => p.1 ≤ p.2), swap,
    squarePairs, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · simp [term, h.le, h, h.ne, Nat.mul_two]
  · simp [term, h]
  · simp [h.not_ge, h.not_gt]

/-- Only pairs of set input bits contribute a power of two. -/
theorem square_expansion (k : ℕ) (f : ℕ → ℕ) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) :
    (∑ i ∈ Icc 1 n, w i * 2 ^ (k * f i)) ^ 2 =
      ∑ p ∈ squarePairs n with w p.1 = 1 ∧ w p.2 = 1, 2 ^ squarePosition k f p := by
  rw [pair_products, sum_filter]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp hp).1
  by_cases h : w p.1 = 1 ∧ w p.2 = 1
  · rw [if_pos h, h.1, h.2, Nat.one_mul, Nat.one_mul, ← pow_add, squarePosition,
      Nat.mul_add, pow_add _ _ (if p.1 = p.2 then 0 else 1)]
    split <;> simp
  · have hi' := hw p.1 hi
    have hj' := hw p.2 hj
    rcases (show w p.1 = 0 ∨ w p.2 = 0 by omega) with hz | hz <;> simp [hz]

/-- Equal pair sums determine their two indices up to permutation. -/
def SidonExponents (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ {i j u v : ℕ}, i ≤ n → j ≤ n → u ≤ n → v ≤ n →
    f i + f j = f u + f v → (i = u ∧ j = v) ∨ (i = v ∧ j = u)

theorem sigma_sidon (n : ℕ) : SidonExponents n (sigma n) := by
  intro i j u v
  exact sidon_sum

def reflectedSigma (n i : ℕ) := sigma n n - sigma n i

theorem reflected_sidon (n : ℕ) : SidonExponents n (reflectedSigma n) := by
  intro i j u v hi hj hu hv heq
  have hm := (sigma_strictMono n).monotone
  have hi' := hm hi
  have hj' := hm hj
  have hu' := hm hu
  have hv' := hm hv
  unfold reflectedSigma at heq
  exact sidon_sum hi hj hu hv (by omega)

/-- Division by k recovers the pair sum since the extra digit is either zero or one. -/
theorem square_position_injective (hk : 2 ≤ k) (hf : SidonExponents n f) :
    Set.InjOn (squarePosition k f) ↑(squarePairs n) := by
  have recover (p : ℕ × ℕ) : squarePosition k f p / k = f p.1 + f p.2 := by
    have h : (if p.1 = p.2 then 0 else 1) < k := by split <;> omega
    rw [squarePosition, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
  intro p hp q hq heq
  obtain ⟨hp', hp_le⟩ := mem_filter.mp hp
  obtain ⟨hq', hq_le⟩ := mem_filter.mp hq
  obtain ⟨hi, hj⟩ := mem_product.mp hp'
  obtain ⟨hu, hv⟩ := mem_product.mp hq'
  have hs : f p.1 + f p.2 = f q.1 + f q.2 := by rw [← recover p, ← recover q, heq]
  rcases hf (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 (mem_Icc.mp hu).2 (mem_Icc.mp hv).2 hs
    with h | h
  · exact Prod.ext_iff.mpr h
  · exact Prod.ext_iff.mpr (by omega)

/-- A bit is set exactly when its unique candidate pair consists of two set inputs. -/
theorem square_testBit (hk : 2 ≤ k) (hf : SidonExponents n f)
    (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) (r : ℕ) :
    ((∑ i ∈ Icc 1 n, w i * 2 ^ (k * f i)) ^ 2).testBit r = true ↔
      ∃ p ∈ squarePairs n, (w p.1 = 1 ∧ w p.2 = 1) ∧ squarePosition k f p = r := by
  let s := (squarePairs n).filter (fun p => w p.1 = 1 ∧ w p.2 = 1)
  have hinj : Set.InjOn (squarePosition k f) ↑s := by
    intro p hp q hq
    exact square_position_injective hk hf (mem_filter.mp hp).1 (mem_filter.mp hq).1
  rw [square_expansion k f hw, ← sum_image hinj (f := fun j => (2 : ℕ) ^ j),
    ← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]
  simp only [mem_image, s, mem_filter, and_assoc]

theorem a_sq_testBit (hk : 2 ≤ k) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) (r : ℕ) :
    ((a n k w) ^ 2).testBit r = true ↔
      ∃ p ∈ squarePairs n, (w p.1 = 1 ∧ w p.2 = 1) ∧ squarePosition k (sigma n) p = r :=
  square_testBit hk (sigma_sidon n) hw r

theorem e_sq_testBit (n : ℕ) (hk : 2 ≤ k) (r : ℕ) :
    ((e n k) ^ 2).testBit r = true ↔
      ∃ p ∈ squarePairs n, squarePosition k (reflectedSigma n) p = r := by
  simpa [e, reflectedSigma] using
    square_testBit (w := fun _ => 1) hk (reflected_sidon n) (fun _ _ => le_rfl) r

end PlanarHgas.Counting
