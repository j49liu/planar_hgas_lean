import PlanarHgas.SlpCost

/-! Gate count for signed integer constants in rational circuits. -/

namespace PlanarHgas.Slp

/-- Euclidean division by two works for both signs. Each step shares
the quotient between the two inputs of the doubling gate, then adds
one if the remainder is nonzero. The base case includes −1. -/
theorem Can.int (S : Set ℚ) {z : ℤ} {τ : ℕ} (h : |z| ≤ (2 : ℤ)^τ) :
    Can S (2*τ + 2) (z : ℚ) := by
  induction τ generalizing z with
  | zero =>
    rw [pow_zero, abs_le] at h
    have hz : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hz with rfl | rfl | rfl
    · simpa using (Can.zero S).sub (Can.one S)
    · simpa using (Can.zero S).weaken (by decide : 1 ≤ 2)
    · simpa using (Can.one S).weaken (by decide : 0 ≤ 2)
  | succ τ ih =>
    rw [pow_succ, abs_le] at h
    have hq := ih (z := z / 2) (abs_le.mpr (by omega))
    let f (_ : Unit) := ((z / 2 : ℤ) : ℚ)
    have hm : Can (S ∪ Set.range f) 0 (f ()) := Can.mem (Or.inr (Set.mem_range_self ()))
    have he : z = z / 2 + z / 2 ∨ z = z / 2 + z / 2 + 1 := by omega
    have hd : Can (S ∪ Set.range f) 2 (z : ℚ) := by
      rcases he with he | he
      · rw [he, Int.cast_add]
        exact (hm.add hm).weaken (by decide)
      · rw [he, Int.cast_add, Int.cast_add, Int.cast_one]
        exact (hm.add hm).add (Can.one _)
    exact (Can.share f (fun _ => hq) hd).weaken (by simp; omega)

end PlanarHgas.Slp
