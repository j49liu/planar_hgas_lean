import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! Bit bounds on reduced numerators and denominators of rational numbers. -/

namespace PlanarHgas.Subdivision

def Sized (k : ℕ) (x : ℚ) : Prop := x.num.natAbs.size ≤ k ∧ x.den.size ≤ k

namespace Sized

variable {x y : ℚ} {m n : ℕ}

theorem mono (hx : Sized m x) (hm : m ≤ n) : Sized n x :=
  ⟨hx.1.trans hm, hx.2.trans hm⟩

theorem pos (hx : Sized m x) : 0 < m := (Nat.size_pos.mpr x.den_pos).trans_le hx.2

theorem of_frac {a b : ℤ} (hb : b ≠ 0) (ha' : a.natAbs.size ≤ m) (hb' : b.natAbs.size ≤ m) :
    Sized m ((a : ℚ) / b) := by
  rw [Sized, ← Rat.divInt_eq_div, Rat.num_divInt, Rat.den_divInt, if_neg hb]
  have h := Int.natAbs_ediv_le_natAbs (b.sign * a) (b.gcd a)
  rw [Int.natAbs_mul, Int.natAbs_sign, if_neg hb, one_mul] at h
  exact ⟨(Nat.size_le_size h).trans ha', (Nat.size_le_size (Nat.div_le_self _ _)).trans hb'⟩

private theorem mul_size {a b : ℕ} (ha : a.size ≤ m) (hb : b.size ≤ n) :
    (a*b).size ≤ m+n := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha) (Nat.size_le.mp hb)

theorem mul (hx : Sized m x) (hy : Sized n y) : Sized (m+n) (x*y) := by
  rw [← Rat.num_divInt_den x, ← Rat.num_divInt_den y, Rat.divInt_mul_divInt, Rat.divInt_eq_div]
  apply of_frac (mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero))
  · rw [Int.natAbs_mul]
    exact mul_size hx.1 hy.1
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact mul_size hx.2 hy.2

theorem inv (hx : Sized m x) : Sized m x⁻¹ := by
  by_cases h : x.num = 0
  · have he : x = 0 := by rw [← Rat.num_div_den x, h, Int.cast_zero, zero_div]
    rwa [he, inv_zero, ← he]
  rw [Sized, Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_sign, if_neg h, if_neg h,
    one_mul, Int.natAbs_natCast]
  exact ⟨hx.2,hx.1⟩

theorem div (hx : Sized m x) (hy : Sized n y) : Sized (m+n) (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem add (hx : Sized m x) (hy : Sized n y) : Sized (m+n+1) (x+y) := by
  rw [← Rat.num_divInt_den x, ← Rat.num_divInt_den y,
    Rat.divInt_add_divInt _ _ (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero),
    Rat.divInt_eq_div]
  apply of_frac (mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero))
  · apply Nat.size_le.mpr
    apply (Int.natAbs_add_le _ _).trans_lt
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      pow_succ, mul_two, mul_comm y.num.natAbs]
    exact Nat.add_lt_add (Nat.size_le.mp (mul_size hx.1 hy.2))
      (Nat.size_le.mp (mul_size hx.2 hy.1))
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (mul_size hx.2 hy.2).trans (Nat.le_succ _)

theorem neg (hx : Sized m x) : Sized m (-x) := by
  simpa only [Sized, Rat.neg_num, Int.natAbs_neg, Rat.neg_den] using hx

theorem sub (hx : Sized m x) (hy : Sized n y) : Sized (m+n+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem zero : Sized 1 0 := by unfold Sized; decide
theorem one : Sized 1 1 := by unfold Sized; decide
theorem two : Sized 2 2 := by unfold Sized; decide

theorem pow (hx : Sized m x) (k : ℕ) : Sized (m*k+1) (x^k) := by
  induction k with
  | zero => simpa using one
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ, Nat.add_right_comm]
    exact ih.mul hx

theorem two_pow (k : ℕ) : Sized (k+1) ((2 : ℚ)^k) := by
  simp [Sized, Rat.num_pow, Rat.den_pow, Int.natAbs_pow, Nat.size_pow]

end Sized
end PlanarHgas.Subdivision
