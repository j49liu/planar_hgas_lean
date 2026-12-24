import PlanarHgas.Counting
import Mathlib.Algebra.Ring.GeomSum

/- Bit widths in the product comparison (§5) and the shifted determinant (§9). -/

namespace PlanarHgas.Counting

open Finset

/-- Distinct positions below r can contribute at most the first r binary digits. -/
private theorem sum_width {α : Type} (s : Finset α) (p x : α → ℕ) (r : ℕ)
    (hinj : Set.InjOn p ↑s) (hpos : ∀ i ∈ s, p i < r)
    (hterm : ∀ i ∈ s, x i ≤ 2 ^ p i) : (∑ i ∈ s, x i) < 2 ^ r := by
  have sub : s.image p ⊆ range r := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (hpos i hi)
  calc
    (∑ i ∈ s, x i) ≤ ∑ i ∈ s, 2 ^ p i := sum_le_sum hterm
    _ = ∑ j ∈ s.image p, 2 ^ j := (sum_image hinj).symm
    _ ≤ ∑ j ∈ range r, 2 ^ j := sum_le_sum_of_subset sub
    _ < 2 ^ r := by
      have h := geom_sum_mul_add (1 : ℕ) r
      rw [Nat.mul_one] at h
      exact Nat.lt_of_succ_le h.le

variable {n k t : ℕ} {w : ℕ → ℕ}

theorem a_lt (hk : 0 < k) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) :
    a n k w < 2 ^ (k * (sigma n n + 1)) := by
  unfold a
  apply sum_width _ (fun i => k * sigma n i)
  · intro i _ j _ hij
    exact (sigma_strictMono n).injective (Nat.eq_of_mul_eq_mul_left hk hij)
  · intro i hi
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le ((sigma_strictMono n).monotone (mem_Icc.mp hi).2)) hk
  · intro i hi
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (k * sigma n i)) (hw i hi)

theorem e_lt (n : ℕ) (hk : 0 < k) : e n k < 2 ^ (k * sigma n n) := by
  unfold e
  apply sum_width _ (fun j => k * (sigma n n - sigma n j))
  · intro i hi j hj hij
    have hiL := (sigma_strictMono n).monotone (mem_Icc.mp hi).2
    have hjL := (sigma_strictMono n).monotone (mem_Icc.mp hj).2
    have he := Nat.eq_of_mul_eq_mul_left hk hij
    exact (sigma_strictMono n).injective (by omega)
  · intro j hj
    have hjL := (sigma_strictMono n).monotone (mem_Icc.mp hj).2
    have hj0 := sigma_strictMono n (show 0 < j from (mem_Icc.mp hj).1)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hk
  · exact fun _ _ => le_rfl

/-- The entire high sum is divisible by the place value above all k central digits. -/
theorem dvd_high (n k : ℕ) (w : ℕ → ℕ) :
    2 ^ (k * (sigma n n + 1)) ∣ high n k w := by
  unfold high
  apply dvd_sum
  intro p hp
  obtain ⟨hp', hlt⟩ := mem_filter.mp hp
  have hσ := sigma_strictMono n hlt
  change _ ∣ w p.1 * 2 ^ position n k p
  apply dvd_mul_of_dvd_right
  exact Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left k (by omega))

theorem high_lt (hk : 0 < k) (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) :
    high n k w < 2 ^ (2 * k * sigma n n) := by
  unfold high
  apply sum_width _ (position n k)
  · intro p hp q hq heq
    obtain ⟨hp', hlt⟩ := mem_filter.mp hp
    obtain ⟨hi, hj⟩ := mem_product.mp hp'
    obtain ⟨hi', hj'⟩ := mem_product.mp (mem_filter.mp hq).1
    exact position_unique hk (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 (mem_Icc.mp hi').2
      (mem_Icc.mp hj').2 hlt.ne' heq
  · intro p hp
    obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp hp).1
    have hiL := (sigma_strictMono n).monotone (mem_Icc.mp hi).2
    have hjL := (sigma_strictMono n).monotone (mem_Icc.mp hj).2
    have hj0 := sigma_strictMono n (show 0 < p.2 from (mem_Icc.mp hj).1)
    rw [position, Nat.mul_assoc, Nat.mul_left_comm 2 k]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hk
  · intro p hp
    have hi := (mem_product.mp (mem_filter.mp hp).1).1
    change w p.1 * 2 ^ position n k p ≤ _
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ position n k p) (hw p.1 hi)

private theorem central_end_le (hn : 0 < n) (k : ℕ) :
    k * (sigma n n + 1) ≤ 2 * k * sigma n n := by
  have hL := sigma_strictMono n hn
  rw [Nat.mul_assoc, Nat.mul_left_comm 2 k]
  exact Nat.mul_le_mul_left k (by omega)

/-- The two lower summands of b fit below the first possible high bit. -/
theorem threshold_block_lt (ht : 0 < t) (htk : t < 2 ^ k) (n : ℕ) :
    (t - 1) * B n k + (B n k - 1) < 2 ^ (k * (sigma n n + 1)) := by
  have hp : 0 < B n k := Nat.pow_pos (by decide)
  have hm := Nat.mul_le_mul_right (B n k) htk.le
  have he : (t - 1) * B n k + B n k = t * B n k := by
    rw [← Nat.succ_mul, show (t - 1).succ = t by omega]
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (k * _), pow_add]
  change _ < 2 ^ k * B n k
  omega

private theorem spacing_pos (hn : 0 < n) (hnk : n < 2 ^ k) : 0 < k := by
  by_contra! h
  rw [show k = 0 by omega, pow_zero] at hnk
  omega

theorem b_lt (ht : 0 < t) (htn : t ≤ n) (hnk : n < 2 ^ k)
    (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) : b n k t w < 2 ^ (2 * k * sigma n n) := by
  have hk := spacing_pos (ht.trans_le htn) hnk
  have hd := Nat.pow_dvd_pow 2 (central_end_le (ht.trans_le htn) k)
  -- Both endpoints are multiples of the same power of two, so the gap fits a block.
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt (high_lt hk hw))
    (Nat.dvd_sub hd (dvd_high n k w))
  have hb := threshold_block_lt ht (htn.trans_lt hnk) n
  unfold b
  omega

/-- With the shift m of §9, u has two disjoint blocks and v has three.
In particular, the sum of the two lower blocks of v stays below the shift of a². -/
theorem shifted_blocks (ht : 0 < t) (htn : t ≤ n) (hnk : n < 2 ^ k)
    (hw : ∀ i ∈ Icc 1 n, w i ≤ 1) :
    let m := 2 * k * sigma n n + 2
    a n k w < 2 ^ m ∧ e n k < 2 ^ m ∧ (e n k) ^ 2 < 2 ^ (m + 1) ∧
      2 ^ (m + 1) * b n k t w + (e n k) ^ 2 < 2 ^ (2 * m) := by
  let m := 2 * k * sigma n n + 2
  have hk := spacing_pos (ht.trans_le htn) hnk
  have hA := central_end_le (ht.trans_le htn) k
  have hE := e_lt n hk
  have hB := b_lt ht htn hnk hw
  have hR : 2 * k * sigma n n = k * sigma n n * 2 := by
    rw [Nat.mul_assoc, Nat.mul_comm 2]
  have hE2 : (e n k) ^ 2 < 2 ^ (2 * k * sigma n n) := by
    rw [hR, pow_mul]
    exact Nat.pow_lt_pow_left hE (by decide)
  have hE' : (e n k) ^ 2 < 2 ^ (m + 1) :=
    hE2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨(a_lt hk hw).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    hE.trans_le (Nat.pow_le_pow_right (by decide) (by omega)), hE', ?_⟩
  have hstep := Nat.mul_le_mul_left (2 ^ (m + 1)) (Nat.succ_le_of_lt hB)
  rw [Nat.mul_succ, ← pow_add] at hstep
  have hu : 2 ^ (m + 1 + 2 * k * sigma n n) ≤ (2 : ℕ) ^ (2 * m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.add_lt_add_left hE' _).trans_le (hstep.trans hu)

end PlanarHgas.Counting
