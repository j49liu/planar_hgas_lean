import PlanarHgas.ConstantDepth

/-! Signed blocks for a polynomial number of weighted bits. A suffix
whose magnitude exceeds T determines the sign regardless of the lower
blocks. While suffixes remain small, the next digit determines the
carry by reduction modulo the radix B > 2T. This gives a local test
on two consecutive blocks at every position. -/

namespace PlanarHgas.Circuits.Arithmetic

def localValue (B T x y : ℤ) := x + B * ((y+T) % B - T)

def wins (T : ℤ) (i : ℕ) (x : ℤ) := (if i = 0 then 0 else T) < x

theorem carry_test {B T : ℤ} (ht : 0 ≤ T) (hb : 2*T < B)
    (u v : ℕ → ℤ) (hv : ∀ i, v i = u i + B * v (i+1))
    (hu : ∀ i, |u i| ≤ T * (B-1)) {L : ℕ} (he : v (L+1) = 0) :
    0 < v 0 ↔ ∃ i ≤ L, wins T i (localValue B T (u i) (u (i+1))) ∧
      ∀ j ≤ L, i < j → |localValue B T (u j) (u (j+1))| ≤ T := by
  let w := fun i => localValue B T (u i) (u (i+1))
  have hpos : 0 < B := by omega
  have local_eq (i : ℕ) (hs : |v (i+1)| ≤ T) : w i = v i := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    have hmod := Int.emod_eq_of_lt (show 0 ≤ v (i+1)+T by omega) (show v (i+1)+T < B by omega)
    have h : (u (i+1)+T) % B = v (i+1)+T := by
      rw [← hmod]
      conv_rhs => rw [hv (i+1),add_right_comm,Int.add_mul_emod_self_left]
    unfold w localValue
    rw [h,add_sub_cancel_right,← hv]
  have pos (i : ℕ) (h : T < v (i+1)) : T < v i := by
    rw [hv]
    linarith [(abs_le.mp (hu i)).1,mul_lt_mul_of_pos_left h hpos]
  have neg (i : ℕ) (h : v (i+1) < -T) : v i < -T := by
    rw [hv]
    linarith [(abs_le.mp (hu i)).2,mul_lt_mul_of_pos_left h hpos]
  have at_zero (i : ℕ) (h : T < v i) : T < v 0 :=
    Nat.decreasingInduction' (P := fun j => T < v j) (fun j _ _ => pos j) (Nat.zero_le _) h
  have neg_zero (i : ℕ) (h : v i < -T) : v 0 < -T :=
    Nat.decreasingInduction' (P := fun j => v j < -T) (fun j _ _ => neg j) (Nat.zero_le _) h
  change 0 < v 0 ↔ ∃ i ≤ L, wins T i (w i) ∧ ∀ j ≤ L, i < j → |w j| ≤ T
  constructor
  · intro h
    let p := fun i => wins T i (v i)
    have h0 : p 0 := h
    classical
    let i := Nat.findGreatest p L
    have hi : i ≤ L := Nat.findGreatest_le _
    have hw : wins T i (v i) := Nat.findGreatest_spec (Nat.zero_le L) h0
    have small (j : ℕ) (hj : j ≤ L+1) (hij : i < j) : |v j| ≤ T := by
      by_cases hj' : j = L+1
      · simpa [hj',he] using ht
      apply abs_le.mpr
      refine ⟨le_of_not_gt (fun hn => by have := neg_zero j hn; omega),le_of_not_gt ?_⟩
      intro hp
      have hp' : p j := by simpa [p,wins,show j ≠ 0 by omega] using hp
      exact hij.not_ge (Nat.le_findGreatest (by omega : j ≤ L) hp')
    refine ⟨i,hi,(local_eq i (small _ (by omega) (by omega))).symm ▸ hw,?_⟩
    intro j hj hij
    rw [local_eq j (small _ (by omega) (by omega))]
    exact small _ (by omega) hij
  · rintro ⟨i,hi,hw,hs⟩
    have sm : |v (i+1)| ≤ T := by
      refine Nat.decreasingInduction' (P := fun j => |v j| ≤ T) ?_
        (by omega : i+1 ≤ L+1) (by simpa [he] using ht)
      intro j hj hij hj'
      rw [← local_eq j hj']
      exact hs _ (by omega) hij
    rw [local_eq i sm,wins] at hw
    by_cases h : i = 0
    · simpa [h] using hw
    exact lt_of_le_of_lt ht (at_zero i (by simpa [h] using hw))

end PlanarHgas.Circuits.Arithmetic
