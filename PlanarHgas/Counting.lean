import PlanarHgas.Sidon
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-
Integer comparison in §5 and the determinant in §9.
Indices start at one. The input function w matters only on Icc 1 n.
-/

namespace PlanarHgas.Counting

open Finset

/-- The place value of the central block, with L = sigma n n. -/
def B (n k : ℕ) : ℕ := 2 ^ (k * sigma n n)

def a (n k : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Icc 1 n, w i * 2 ^ (k * sigma n i)

def e (n k : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 n, 2 ^ (k * (sigma n n - sigma n j))

private def pairs (n : ℕ) := Icc 1 n ×ˢ Icc 1 n

/-- The product term for (i,j) occupies position k(σᵢ + (L - σⱼ)). -/
def position (n k : ℕ) (p : ℕ × ℕ) : ℕ :=
  k * (sigma n p.1 + (sigma n n - sigma n p.2))

private def term (n k : ℕ) (w : ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  w p.1 * 2 ^ position n k p

def high (n k : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ p ∈ pairs n with p.2 < p.1, term n k w p

def low (n k : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ p ∈ pairs n with p.1 < p.2, term n k w p

def b (n k t : ℕ) (w : ℕ → ℕ) : ℕ :=
  high n k w + (t - 1) * B n k + (B n k - 1)

variable {n k t : ℕ} {w : ℕ → ℕ}

theorem sigma_strictMono (n : ℕ) : StrictMono (sigma n) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hij (Nat.succ_pos _))
    (Nat.pow_le_pow_left hij.le 2)

theorem e_pos (hn : 0 < n) (k : ℕ) : 0 < e n k :=
  sum_pos (fun _ _ => Nat.pow_pos (by decide)) ⟨n, mem_Icc.mpr ⟨hn, le_rfl⟩⟩

private theorem expand_product (n k : ℕ) (w : ℕ → ℕ) :
    a n k w * e n k = ∑ p ∈ pairs n, term n k w p := by
  unfold a e pairs
  rw [sum_mul, sum_product]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [term, position, Nat.mul_add, pow_add, Nat.mul_assoc]

theorem decomposition (n k : ℕ) (w : ℕ → ℕ) :
    a n k w * e n k = high n k w + B n k * (∑ i ∈ Icc 1 n, w i) + low n k w := by
  have diag : (∑ p ∈ pairs n, if p.1 = p.2 then B n k * w p.1 else 0) =
      B n k * ∑ i ∈ Icc 1 n, w i := by
    rw [pairs, sum_product, mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [hi]
  rw [expand_product, high, low, ← diag, sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hp
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · have hi := (mem_Icc.mp (mem_product.mp hp).1).2
    have hs := (sigma_strictMono n).monotone hi
    simp [term, position, Nat.add_sub_of_le hs, B, Nat.mul_comm]
  · simp [h, h.ne', h.not_gt]

/-- Equal off-diagonal bit positions determine the ordered pair. -/
theorem position_unique (hk : 0 < k) {p q : ℕ × ℕ}
    (hi : p.1 ≤ n) (hj : p.2 ≤ n) (hi' : q.1 ≤ n) (hj' : q.2 ≤ n)
    (hne : p.1 ≠ p.2) (heq : position n k p = position n k q) : p = q := by
  have hjL := (sigma_strictMono n).monotone hj
  have hjL' := (sigma_strictMono n).monotone hj'
  unfold position at heq
  have h := Nat.eq_of_mul_eq_mul_left hk heq
  exact Prod.ext_iff.mpr (sidon_diff hi hj hi' hj' hne (by omega))

private theorem sum_powers_lt (r : ℕ) : (∑ j ∈ range r, 2 ^ j) < 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    omega

/-- Each low term uses a distinct position below kL, hence the sum cannot carry into kL. -/
theorem low_lt (hk : 0 < k) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) :
    low n k w < B n k := by
  let s := (pairs n).filter fun p => p.1 < p.2
  have inj : Set.InjOn (position n k) ↑s := by
    intro p hp q hq heq
    obtain ⟨hp', hlt⟩ := mem_filter.mp hp
    obtain ⟨hi, hj⟩ := mem_product.mp hp'
    obtain ⟨hi', hj'⟩ := mem_product.mp (mem_filter.mp hq).1
    exact position_unique hk (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 (mem_Icc.mp hi').2
      (mem_Icc.mp hj').2 hlt.ne heq
  have sub : s.image (position n k) ⊆ range (k * sigma n n) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    obtain ⟨hp', hlt⟩ := mem_filter.mp hp
    have hjn := (mem_Icc.mp (mem_product.mp hp').2).2
    have hl := sigma_strictMono n hlt
    have hu := (sigma_strictMono n).monotone hjn
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (by omega) hk)
  calc
    low n k w ≤ ∑ p ∈ s, 2 ^ position n k p := by
      apply sum_le_sum
      intro p hp
      have hi := (mem_product.mp (mem_filter.mp hp).1).1
      simpa only [term, Nat.one_mul] using
        Nat.mul_le_mul_right (2 ^ position n k p) (hw p.1 hi)
    _ = ∑ j ∈ s.image (position n k), 2 ^ j := (sum_image inj).symm
    _ ≤ ∑ j ∈ range (k * sigma n n), 2 ^ j := sum_le_sum_of_subset sub
    _ < B n k := sum_powers_lt _

/-- The comparison holds for every positive threshold and every positive spacing. -/
theorem threshold (hk : 0 < k) (ht : 0 < t) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) :
    b n k t w < a n k w * e n k ↔ t ≤ ∑ i ∈ Icc 1 n, w i :=
  threshold_comparison ht (low_lt hk hw) (decomposition n k w) rfl

/-- Trace and determinant signs for the linear GAS construction in Theorem 5.4.
The matrix has rows (-a,b) and (1,-e). -/
theorem majority_trace_det (hn : 0 < n) (hk : 0 < k) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) :
    let A : ℤ := a n k w
    let C : ℤ := b n k ((n + 1) / 2) w
    let E : ℤ := e n k
    (-A - E < 0) ∧ (0 < (-A) * (-E) - C ↔ n ≤ 2 * ∑ i ∈ Icc 1 n, w i) := by
  dsimp only
  constructor
  · have := e_pos hn k
    omega
  · rw [neg_mul_neg, sub_pos]
    have h := threshold hk (show 0 < (n + 1) / 2 by omega) hw
    norm_cast
    exact h.trans (by omega)

/-- Present wires contribute two copies of their bit, absent ones the pair
(0,1). A majority of the 2N slots is equivalent to a majority among the
present wires, including the tie case. -/
theorem padded_majority {ι : Type} [DecidableEq ι] (slots wires : Finset ι)
    (h : wires ⊆ slots) (bit : ι → ℕ) :
    slots.card ≤ (∑ i ∈ slots, if i ∈ wires then 2 * bit i else 1) ↔
      wires.card ≤ 2 * ∑ i ∈ wires, bit i := by
  rw [← sum_sdiff h]
  have h₁ : (∑ i ∈ slots \ wires, if i ∈ wires then 2 * bit i else 1) =
      (slots \ wires).card := by
    rw [sum_congr rfl (g := fun _ => (1 : ℕ))
      (fun i hi => if_neg (mem_sdiff.mp hi).2)]
    simp
  have h₂ : (∑ i ∈ wires, if i ∈ wires then 2 * bit i else 1) =
      2 * ∑ i ∈ wires, bit i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun i hi => if_pos hi)
  rw [h₁, h₂, card_sdiff_of_subset h]
  have := card_le_card h
  omega

private theorem sigma_pos (n : ℕ) {i : ℕ} (hi : 0 < i) : 0 < sigma n i := by
  have h := sigma_strictMono n hi
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) h

theorem a_even (hk : 0 < k) (n : ℕ) (w : ℕ → ℕ) : a n k w % 2 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  apply dvd_sum
  intro i hi
  have hp := Nat.mul_pos hk (sigma_pos n (mem_Icc.mp hi).1)
  exact dvd_mul_of_dvd_right (dvd_pow_self 2 hp.ne') _

theorem b_odd (hn : 0 < n) (hk : 0 < k) (t : ℕ) (w : ℕ → ℕ) :
    b n k t w % 2 = 1 := by
  have hh : 2 ∣ high n k w := by
    apply dvd_sum
    intro p hp
    have hi := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).1
    have he : 0 < position n k p :=
      Nat.mul_pos hk (Nat.add_pos_left (sigma_pos n hi) _)
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 he.ne') _
  have hd : 2 ∣ B n k := dvd_pow_self 2 (Nat.mul_pos hk (sigma_pos n hn)).ne'
  have hm : 2 ∣ (t - 1) * B n k := dvd_mul_of_dvd_right hd _
  have hp : 0 < B n k := Nat.pow_pos (by decide)
  unfold b
  omega

/-- The shifted determinant never vanishes and its negative sign detects the threshold. -/
theorem determinant (m : ℕ) (hn : 0 < n) (hk : 0 < k) (ht : 0 < t)
    (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) :
    let D := shiftedDet m (a n k w) (b n k t w) (e n k)
    D ≠ 0 ∧ (D < 0 ↔ t ≤ ∑ i ∈ Icc 1 n, w i) ∧ (0 < D ↔ (∑ i ∈ Icc 1 n, w i) < t) :=
  shifted_det_threshold m ht (low_lt hk hw) (decomposition n k w) rfl
    (a_even hk n w) (b_odd hn hk t w)

end PlanarHgas.Counting
