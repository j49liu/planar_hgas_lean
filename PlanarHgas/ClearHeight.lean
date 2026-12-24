import PlanarHgas.DenseHermite
import PlanarHgas.EmitDense

/-! Heights after clearing dense rational lists. The bound uses the number of
possible nonzero slots, so trailing zero padding does not enlarge it. -/

namespace PlanarHgas.DenseRat

open Polynomial Slp.Emit

variable {n t s : ℕ} {xs ys : List ℚ}

/-- Each coefficient has a bounded numerator and denominator, and all slots
at index n or above are zero. -/
def SlotBounds (xs : List ℚ) (n t s : ℕ) : Prop :=
  ∀ i : ℕ, let q := xs[i]?.getD 0
    |q.num| ≤ (2 : ℤ) ^ t ∧ q.den ≤ 2 ^ s ∧ (n ≤ i → q = 0)

/-- The denominator of a zero coefficient is one, including slots beyond
the degree of the polynomial. -/
theorem SlotBounds.common_le (h : SlotBounds xs n t s) : common xs ≤ 2 ^ (n*s) := by
  induction xs generalizing n with
  | nil => simp [common]; exact Nat.one_le_pow _ _ (by decide)
  | cons x xs ih =>
    have hh : |x.num| ≤ (2 : ℤ)^t ∧ x.den ≤ 2^s ∧ (n ≤ 0 → x = 0) := by
      simpa only [List.getElem?_cons_zero, Option.getD_some] using h 0
    have ht : SlotBounds xs (n-1) t s := by
      intro i
      have h' := h (i+1)
      simp only [List.getElem?_cons_succ] at h'
      exact ⟨h'.1, h'.2.1, fun hi => h'.2.2 (by omega)⟩
    rw [show common (x :: xs) = x.den * common xs by simp [common]]
    specialize ih ht
    cases n with
    | zero =>
      rw [hh.2.2 le_rfl, Rat.den_zero, one_mul]
      exact ih
    | succ n =>
      rw [Nat.succ_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul ih hh.2.1

private theorem bits_le_of_mem {xs : List ℤ} {k : ℕ}
    (h : ∀ z ∈ xs, |z| ≤ (2 : ℤ)^k) : bits xs ≤ k + 1 := by
  induction xs with
  | nil => simp [bits]
  | cons z xs ih =>
    rw [bits]
    apply max_le _ (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)))
    by_cases hz : z.natAbs = 0
    · simp [hz]
    have ha := h z List.mem_cons_self
    rw [← Int.natCast_natAbs] at ha
    have hb : z.natAbs ≤ 2 ^ k := by exact_mod_cast ha
    exact (Nat.log2_lt hz).mpr (hb.trans_lt (pow_lt_pow_right₀ (by decide) (by omega)))

theorem SlotBounds.clear_bits (h : SlotBounds xs n t s) {d k : ℕ} (hd : d ≤ 2 ^ k) :
    bits (clear d xs) ≤ t + k + 1 := by
  apply bits_le_of_mem
  intro z hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  have ha := (h i).1
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at ha
  rw [abs_mul, Int.abs_natCast, pow_add]
  have hb : d / xs[i].den ≤ 2 ^ k := (Nat.div_le_self _ _).trans hd
  exact mul_le_mul ha (by exact_mod_cast hb) (by positivity) (by positivity)

theorem clearPair_bits (hx : SlotBounds xs n t s) (hy : SlotBounds ys n t s) :
    bits (clearPair xs ys).1 ≤ t + 2*(n*s) + 1 ∧
    bits (clearPair xs ys).2 ≤ t + 2*(n*s) + 1 := by
  have hd : common (xs ++ ys) ≤ 2 ^ (2*(n*s)) := by
    rw [two_mul, pow_add, show common (xs ++ ys) = common xs * common ys by simp [common]]
    exact Nat.mul_le_mul hx.common_le hy.common_le
  exact ⟨hx.clear_bits hd, hy.clear_bits hd⟩

private theorem rat_fraction {a b : ℤ} {q : ℚ} (hb : b ≠ 0) (he : (b : ℝ) * q = a) :
    |q.num| ≤ |a| ∧ (q.den : ℤ) ≤ |b| ∧ (a = 0 → q = 0) := by
  have hq : q = (a : ℚ) / b := by
    apply (eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast he
  obtain ⟨u, hn, hd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a hb
  rw [← hq] at hn hd
  have hu := Int.one_le_abs (left_ne_zero_of_mul (hd ▸ hb : u * q.den ≠ 0))
  refine ⟨?_, ?_, fun h => by rw [hq,h,Int.cast_zero,zero_div]⟩
  · exact (le_mul_of_one_le_left (abs_nonneg _) hu).trans_eq (by rw [← abs_mul, ← hn])
  · apply (le_mul_of_one_le_left (by positivity) hu).trans_eq
    rw [← Int.abs_natCast, ← abs_mul, ← hd]

/-- Convert a polynomial identity with an integral common denominator into
bounds on the actual reduced rational entries of the list. -/
theorem slotBounds_of_scaled {b l : ℤ} {F : ℤ[X]} {u : ℕ} (hb : b ≠ 0)
    (hden : |b| ≤ (2 : ℤ)^s) (hl : |l| ≤ (2 : ℤ)^u)
    (hf : ∀ i, |F.coeff i| ≤ (2 : ℤ)^t) (hn : F.natDegree < n)
    (he : C (b : ℝ) * poly xs = C (l : ℝ) * F.map (algebraMap ℤ ℝ)) :
    SlotBounds xs n (u + t) s := by
  intro i
  have h := congrArg (fun p : ℝ[X] => p.coeff i) he
  simp only [coeff_C_mul, coeff_poly, coeff_map] at h
  have h' : (b : ℝ) * (xs[i]?.getD 0 : ℚ) = ((l * F.coeff i : ℤ) : ℝ) := by
    rw [Int.cast_mul]
    exact h
  obtain ⟨ha, hd, hz⟩ := rat_fraction hb h'
  refine ⟨ha.trans ?_, ?_, fun hi => hz ?_⟩
  · rw [abs_mul, pow_add]
    exact mul_le_mul hl (hf i) (abs_nonneg _) (by positivity)
  · exact_mod_cast hd.trans hden
  · rw [coeff_eq_zero_of_natDegree_lt (hn.trans_le hi), mul_zero]

end PlanarHgas.DenseRat
