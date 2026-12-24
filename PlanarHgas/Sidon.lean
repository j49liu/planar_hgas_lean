import Std

namespace PlanarHgas

/-- Base for the Sidon exponents of Lemma 5.3. -/
def W (n : Nat) : Nat := 2 * n ^ 2 + 1

def sigma (n i : Nat) : Nat := W n * i + i ^ 2

private theorem splitSum (n i j : Nat) :
    sigma n i + sigma n j = W n * (i + j) + (i ^ 2 + j ^ 2) := by
  unfold sigma
  rw [Nat.mul_add]
  omega

-- The sum of two squares fits in the low digit in base W.
private theorem highDigit {n i j : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    (sigma n i + sigma n j) / W n = i + j := by
  have hp : 0 < W n := Nat.succ_pos _
  have hsmall : i ^ 2 + j ^ 2 < W n := by
    have := Nat.add_le_add (Nat.pow_le_pow_left hi 2) (Nat.pow_le_pow_left hj 2)
    unfold W
    omega
  rw [splitSum, Nat.mul_add_div hp, Nat.div_eq_of_lt hsmall, Nat.add_zero]

private theorem factorPair {i j k l : Int} (hs : i + j = k + l)
    (hq : i ^ 2 + j ^ 2 = k ^ 2 + l ^ 2) : (i - k) * (i - l) = 0 := by
  grind

/-- Equal sums of two exponents determine the indices up to permutation. -/
theorem sidon_sum {n i j k l : Nat}
    (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hl : l ≤ n)
    (h : sigma n i + sigma n j = sigma n k + sigma n l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hs := congrArg (fun x => x / W n) h
  dsimp only at hs
  rw [highDigit hi hj, highDigit hk hl] at hs
  rw [splitSum, splitSum, hs] at h
  have hq := Nat.add_left_cancel h
  have hs' : (i : Int) + j = k + (l : Int) := by omega
  have hq' : (i : Int) ^ 2 + (j : Int) ^ 2 = (k : Int) ^ 2 + (l : Int) ^ 2 := by
    simpa only [Int.natCast_add, Int.natCast_pow] using congrArg Int.ofNat hq
  have := Int.mul_eq_zero.mp (factorPair hs' hq')
  omega

/-- Directed differences use integer subtraction, including for decreasing pairs. -/
theorem sidon_diff {n i j k l : Nat}
    (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hl : l ≤ n) (hne : i ≠ j)
    (h : (sigma n i : Int) - sigma n j = (sigma n k : Int) - sigma n l) :
    i = k ∧ j = l := by
  have hsum : sigma n i + sigma n l = sigma n k + sigma n j := by omega
  rcases sidon_sum hi hl hk hj hsum with h₁ | h₂
  · exact ⟨h₁.1, h₁.2.symm⟩
  · exact (hne h₂.1).elim

theorem sidon_diff_ne_zero {n i j k l : Nat}
    (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hl : l ≤ n)
    (hne : (sigma n i : Int) - sigma n j ≠ 0)
    (h : (sigma n i : Int) - sigma n j = (sigma n k : Int) - sigma n l) :
    i = k ∧ j = l := by
  apply sidon_diff hi hj hk hl _ h
  intro hij
  exact hne (by rw [hij, Int.sub_self])

/-- For the product decomposition of §5, B is the place value and s the bit count. -/
theorem threshold_comparison {a b e B high low s t : Nat}
    (ht : 0 < t) (hlo : low < B)
    (hprod : a * e = high + B * s + low)
    (hb : b = high + (t - 1) * B + (B - 1)) :
    b < a * e ↔ t ≤ s := by
  have htB : t * B = (t - 1) * B + B := by
    rw [← Nat.succ_mul, show (t - 1).succ = t by omega]
  rw [Nat.mul_comm B s] at hprod
  constructor
  · intro h
    by_cases hts : t ≤ s
    · exact hts
    have hmul := Nat.mul_le_mul_right B (show s + 1 ≤ t by omega)
    rw [Nat.succ_mul] at hmul
    omega
  · intro h
    have hmul := Nat.mul_le_mul_right B h
    omega

theorem no_tie {a b : Nat} (e : Nat) (ha : a % 2 = 0) (hb : b % 2 = 1) :
    a * e ≠ b := by
  have h : (a * e) % 2 = 0 := by rw [Nat.mul_mod, ha, Nat.zero_mul]
  omega

def shiftedU (m : Nat) (a e : Int) : Int := 2 ^ m * a + e

def shiftedV (m : Nat) (a b e : Int) : Int :=
  2 ^ (2 * m) * a ^ 2 + 2 ^ (m + 1) * b + e ^ 2

def shiftedDet (m : Nat) (a b e : Int) : Int :=
  shiftedV m a b e - (shiftedU m a e) ^ 2

theorem shifted_det_identity (m : Nat) (a b e : Int) :
    shiftedDet m a b e = 2 ^ (m + 1) * (b - a * e) := by
  unfold shiftedDet shiftedV shiftedU
  rw [Nat.two_mul, Int.pow_add, Int.pow_succ]
  grind

theorem shifted_det_sign (m : Nat) (a b e : Int) :
    (shiftedDet m a b e < 0 ↔ b < a * e) ∧
    (0 < shiftedDet m a b e ↔ a * e < b) := by
  rw [shifted_det_identity]
  have hp : (0 : Int) < 2 ^ (m + 1) := Int.pow_pos (by decide)
  have hneg := Int.mul_lt_mul_left (b := b - a * e) (c := 0) hp
  have hpos := Int.mul_lt_mul_left (b := 0) (c := b - a * e) hp
  rw [Int.mul_zero] at hneg hpos
  omega

/-- Strict signs of the determinant in §9 under the product and parity hypotheses. -/
theorem shifted_det_threshold (m : Nat) {a b e B high low s t : Nat}
    (ht : 0 < t) (hlo : low < B)
    (hprod : a * e = high + B * s + low)
    (hb : b = high + (t - 1) * B + (B - 1))
    (haeven : a % 2 = 0) (hbodd : b % 2 = 1) :
    shiftedDet m a b e ≠ 0 ∧ (shiftedDet m a b e < 0 ↔ t ≤ s) ∧
      (0 < shiftedDet m a b e ↔ s < t) := by
  have comp := threshold_comparison ht hlo hprod hb
  have hne := no_tie e haeven hbodd
  have signs := shifted_det_sign m a b e
  rw [← Int.natCast_mul] at signs
  omega

end PlanarHgas
