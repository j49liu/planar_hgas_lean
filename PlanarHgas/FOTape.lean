import PlanarHgas.FOAdd

/-! Read fixed-width registers from the bits of a quantified integer.
Addresses of registers are shifts because their width is a power of two. -/

namespace PlanarHgas.Circuits.FO

variable {A : Type} {Γ : Context A} {O : Language} {x y : A → ℕ}

theorem Value.by_bits {b : A → ℕ} (hb : Term Γ b) (he : ∀ a, x a ≤ b a)
    (h : Bare O Γ.up (fun a => (x a.1).testBit a.2 = true)) : Value O Γ x := by
  refine ⟨⟨_,hb,he⟩,?_⟩
  have hr : Bare O Γ.up.up (fun a => a.1.2.testBit a.2 = (x a.1.1).testBit a.2) := by
    apply ((Value.snd.fst.bit .snd).iff (h.ren (Ren.fst Γ).up)).congr
    exact fun _ => Bool.eq_iff_iff.symm
  apply (Bare.ex (p := fun a j => a.2.testBit j ≠ (x a.1).testBit j)
    (Term.snd.add hb.fst) ?_ hr.not).not.congr
  · intro a
    simp only [ne_eq,not_exists,not_not]
    exact ⟨Nat.eq_of_testBit_eq,fun h j => by rw [h]⟩
  · rintro ⟨a,z⟩ ⟨j,hj⟩
    refine ⟨j,?_,hj⟩
    dsimp at *
    by_contra! h
    have := he a
    have := Nat.lt_two_pow_self (n := j)
    exact hj ((Nat.testBit_lt_two_pow (by omega)).trans
      (Nat.testBit_lt_two_pow (by omega)).symm)

theorem Value.min (hx : Value O Γ x) (hy : Value O Γ y) :
    Value O Γ (fun a => min (x a) (y a)) := by
  obtain ⟨b,hb,he⟩ := hx.bound
  refine ⟨⟨b,hb,fun a => (min_le_left _ _).trans (he a)⟩,?_⟩
  apply (((hx.le hy).fst.and hx.graph).or ((hy.le hx).fst.and hy.graph)).congr
  intro a
  omega

theorem pow_size_bound (m : ℕ) : 2^m.size ≤ m+m+1 := by
  by_cases h : m.size = 0
  · simp [h]
  have ht := Nat.lt_size.mp (show m.size-1 < m.size by omega)
  have hs := congrArg (fun k => 2^k) (show m.size = m.size-1+1 by omega)
  dsimp at hs
  rw [pow_succ] at hs
  omega

theorem Value.shift_size (hx : Value O Γ x) (hy : Value O Γ y) :
    Value O Γ (fun a => x a * 2^(y a).size) := by
  obtain ⟨_,hb,he⟩ := hx.bound
  obtain ⟨_,hc,hf⟩ := hy.bound
  apply Value.by_bits (hb.mul ((hc.add hc).add (.const 1)))
    (fun a => Nat.mul_le_mul (he a) ((pow_size_bound _).trans
      (Nat.add_le_add_right (Nat.add_le_add (hf a) (hf a)) _)))
  apply ((hy.size.fst.le .snd).and (hx.fst.bit (Value.snd.sub hy.size.fst))).congr
  intro a
  simp only [← Nat.shiftLeft_eq,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]

namespace Tape

def width (m : ℕ) := 2 ^ m.size.size

def cell (t i w : ℕ) := t / 2^i % 2^w

theorem cell_bit (t i w j : ℕ) :
    (cell t i w).testBit j = true ↔ j < w ∧ t.testBit (j+i) = true := by
  simp [cell,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]

theorem cell_trunc (t i w k : ℕ) (h : i+w ≤ k) : cell (t % 2^k) i w = cell t i w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff,cell_bit,cell_bit,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨h,_,ht⟩ => ⟨h,ht⟩,fun ⟨h,ht⟩ => ⟨h,by omega,ht⟩⟩

theorem pack {w : ℕ} (hw : 0 < w) (b : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^w)
    (hz : ∀ i, b ≤ i*w → f i = 0) :
    ∃ t < 2^(b+w), ∀ i, cell t (i*w) w = f i := by
  induction b using Nat.strong_induction_on generalizing f with
  | h b ih =>
    by_cases hb : b = 0
    · exact ⟨0,by positivity,fun i => by simp [cell,hz i (by omega)]⟩
    obtain ⟨t,ht,ht'⟩ := ih (b-w) (by omega) (fun i => f (i+1)) (fun i => hf _) (by
      intro i hi
      apply hz
      rw [Nat.succ_mul]
      omega)
    have ht'' : t < 2^b := by
      by_cases hl : w ≤ b
      · simpa [Nat.sub_add_cancel hl] using ht
      have he := ht' 0
      simp [cell,hz 1 (by simpa using (le_of_not_ge hl))] at he
      rw [Nat.sub_eq_zero_of_le (by omega : b ≤ w),zero_add] at ht
      rw [Nat.mod_eq_of_lt ht] at he
      rw [he]
      positivity
    refine ⟨f 0 + 2^w*t,?_,?_⟩
    · rw [pow_add,mul_comm (2^b)]
      have := Nat.mul_le_mul_left (2^w) ht''
      rw [Nat.mul_succ] at this
      have := hf 0
      omega
    · intro i
      cases i with
      | zero => simp [cell,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0)]
      | succ i =>
        rw [Nat.succ_mul,add_comm (i*w),cell,pow_add,← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (hf 0),zero_add]
        exact ht' i

theorem width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

theorem width_ge (m : ℕ) : m < 2^width m :=
  Nat.size_le.mp (Nat.size_le.mp (le_refl _)).le

private theorem square_bound (k : ℕ) : k*k ≤ 2 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 3
    · interval_cases k <;> decide
    rw [pow_succ]
    nlinarith

theorem bound (m : ℕ) : width m * width m + width m + width m ≤ 64 * (m+1) := by
  have hu := pow_size_bound m.size
  have he := pow_size_bound m
  have hs := square_bound m.size
  have ht : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold width
  have := Nat.mul_le_mul hu hu
  nlinarith

end Tape

open Tape

theorem Value.width (hx : Value O Γ x) : Value O Γ (fun a => Tape.width (x a)) := by
  simpa only [one_mul,Tape.width] using (Value.const 1).shift_size hx.size

theorem Value.offset (hx : Value O Γ x) (hy : Value O Γ y) :
    Value O Γ (fun a => x a * Tape.width (y a)) := hx.shift_size hy.size

theorem Value.cell {w : A → ℕ} (hx : Value O Γ x) (hy : Value O Γ y)
    (hw : Value O Γ w) : Value O Γ (fun a => Tape.cell (x a) (y a) (w a)) := by
  obtain ⟨_,hb,he⟩ := hx.bound
  apply Value.by_bits hb (fun a =>
    (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans (he a)))
  exact ((Value.snd.lt hw.fst).and (hx.fst.bit (Value.snd.add hy.fst))).congr
    (fun a => (cell_bit _ _ _ _).symm)

end PlanarHgas.Circuits.FO
