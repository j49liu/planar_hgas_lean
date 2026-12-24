import PlanarHgas.FOBare

/-! Addition, subtraction and bit length in the order and BIT grammar. -/

namespace PlanarHgas.Circuits.FO

variable {A : Type} {Γ : Context A} {O : Language}
  {x y i z : A → ℕ} {u v : A → Bool}

private def carry (x y i : ℕ) := decide (2^i ≤ x % 2^i + y % 2^i)

private theorem carry_succ (x y i : ℕ) :
    carry x y (i+1) = true ↔
      (x.testBit i = true ∧ y.testBit i = true) ∨
      ((x.testBit i = true ∨ y.testBit i = true) ∧ carry x y i = true) := by
  have hx := Nat.mod_lt x (show 0 < 2^i by positivity)
  have hy := Nat.mod_lt y (show 0 < 2^i by positivity)
  simp only [carry,decide_eq_true_eq,Nat.mod_pow_succ,← Nat.toNat_testBit]
  rw [Nat.pow_succ]
  cases x.testBit i <;> cases y.testBit i <;> simp <;> omega

private theorem carry_rule (x y i : ℕ) :
    carry x y i = true ↔ ∃ j ≤ i, j < i ∧ x.testBit j = true ∧ y.testBit j = true ∧
      ∀ k ≤ i, j < k → k < i → x.testBit k = true ∨ y.testBit k = true := by
  induction i with
  | zero => simp [carry,Nat.mod_one]
  | succ i ih =>
    rw [carry_succ,ih]
    constructor
    · rintro (⟨hx,hy⟩|⟨hb,j,hj,hj',hx,hy,h⟩)
      · exact ⟨i,by omega,by omega,hx,hy,fun _ _ _ _ => by omega⟩
      · refine ⟨j,by omega,by omega,hx,hy,?_⟩
        intro k _ hl hg
        rcases (show k ≤ i by omega).eq_or_lt with rfl|hk
        · exact hb
        · exact h k hk.le hl hk
    · rintro ⟨j,_,hj,hx,hy,h⟩
      rcases (show j ≤ i by omega).eq_or_lt with rfl|hk
      · exact Or.inl ⟨hx,hy⟩
      · exact Or.inr ⟨h i (by omega) hk (by omega),j,hk.le,hk,hx,hy,
          fun k _ hl hg => h k (by omega) hl (by omega)⟩

private theorem bit_add (x y i : ℕ) :
    (x+y).testBit i = (x.testBit i ^^ (y.testBit i ^^ carry x y i)) := by
  let b := x+y+i+1
  have hb := Nat.lt_two_pow_self (n := b)
  have hx : x < 2^b := by omega
  have hy : y < 2^b := by omega
  have hz : x+y < 2^b := by omega
  have h := BitVec.getLsbD_add (show i < b by omega) (BitVec.ofNat b x) (BitVec.ofNat b y)
  simpa [BitVec.getLsbD,BitVec.carry,carry,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt hz] using h

private theorem bit_carry (hx : Value O Γ x) (hy : Value O Γ y) (hi : Value O Γ i) :
    Bare O Γ (fun a => carry (x a) (y a) (i a) = true) := by
  simp only [carry_rule]
  apply hi.ex
  refine (Value.snd.lt hi.fst).and ((hx.fst.bit .snd).and ((hy.fst.bit .snd).and ?_))
  apply hi.fst.all
  exact (Value.snd.fst.lt .snd).imp ((Value.snd.lt hi.fst.fst).imp
    ((hx.fst.fst.bit .snd).or (hy.fst.fst.bit .snd)))

private theorem xor_true (hu : Bare O Γ (fun a => u a = true))
    (hv : Bare O Γ (fun a => v a = true)) :
    Bare O Γ (fun a => (u a ^^ v a) = true) := by
  apply (hu.iff hv).not.congr
  intro a
  cases u a <;> cases v a <;> simp

theorem Value.add (hx : Value O Γ x) (hy : Value O Γ y) : Value O Γ (fun a => x a + y a) := by
  obtain ⟨_,ht,he⟩ := hx.bound
  obtain ⟨_,hs,he'⟩ := hy.bound
  refine ⟨⟨_,ht.add hs,fun a => Nat.add_le_add (he a) (he' a)⟩,?_⟩
  have hr : Bare O Γ.up.up (fun a => a.1.2.testBit a.2 =
      (x a.1.1 + y a.1.1).testBit a.2) := by
    apply ((Value.snd.fst.bit .snd).iff
      (xor_true (hx.fst.fst.bit .snd)
        (xor_true (hy.fst.fst.bit .snd) (bit_carry hx.fst.fst hy.fst.fst .snd)))).congr
    intro a
    rw [bit_add]
    exact Bool.eq_iff_iff.symm
  apply (Bare.ex (p := fun a j => a.2.testBit j ≠ (x a.1 + y a.1).testBit j)
    (Term.snd.add (ht.add hs).fst) ?_ hr.not).not.congr
  · intro a
    simp only [ne_eq,not_exists,not_not]
    exact ⟨Nat.eq_of_testBit_eq,fun h j => by rw [h]⟩
  · rintro ⟨a,z⟩ ⟨j,hj⟩
    refine ⟨j,?_,hj⟩
    dsimp at *
    by_contra! h
    have := he a
    have := he' a
    have := Nat.lt_two_pow_self (n := j)
    exact hj ((Nat.testBit_lt_two_pow (by omega)).trans
      (Nat.testBit_lt_two_pow (by omega)).symm)

theorem Value.sub (hx : Value O Γ x) (hy : Value O Γ y) : Value O Γ (fun a => x a - y a) := by
  obtain ⟨b,hb,he⟩ := hx.bound
  refine ⟨⟨b,hb,fun a => (Nat.sub_le _ _).trans (he a)⟩,?_⟩
  apply (((Value.snd.add hy.fst).eq hx.fst).or
    ((hx.fst.lt hy.fst).and (Value.snd.eq (.const 0)))).congr
  intro a
  omega

theorem Value.size (hx : Value O Γ x) : Value O Γ (fun a => (x a).size) := by
  obtain ⟨b,hb,he⟩ := hx.bound
  refine ⟨⟨b,hb,fun a => (Nat.size_le.mpr Nat.lt_two_pow_self).trans (he a)⟩,?_⟩
  have ht : Bare O Γ.up (fun a => ∀ i ≤ x a.1, (x a.1).testBit i = true → i < a.2) := by
    apply hx.fst.all
    exact (hx.fst.fst.bit .snd).imp (Value.snd.lt Value.snd.fst)
  apply (ht.and ((Value.snd.eq (.const 0)).or
    (hx.fst.bit (Value.snd.sub (.const 1))))).congr
  rintro ⟨a,k⟩
  dsimp
  have hs : (x a).size ≤ x a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hb' (i : ℕ) (h : (x a).testBit i = true) : i < (x a).size := by
    by_contra! hi
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (Nat.size_le.mp hi)).symm.trans h)
  have ht' (h : 0 < (x a).size) : (x a).testBit ((x a).size - 1) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    have ha := Nat.lt_size.mp (show (x a).size - 1 < (x a).size by omega)
    have hh := Nat.size_le.mp (show (x a).size ≤ (x a).size - 1 + 1 by omega)
    rw [pow_succ] at hh
    have ha' : 1 * 2 ^ ((x a).size - 1) ≤ x a := by simpa using ha
    rw [Nat.div_eq_of_lt_le ha' (by omega)]
  constructor
  · rintro ⟨h,h'⟩
    have : (x a).size ≤ k := by
      by_cases h₀ : 0 < (x a).size
      · have := h _ (by omega : (x a).size - 1 ≤ x a) (ht' h₀)
        omega
      · omega
    rcases h' with h'|h'
    · omega
    · have := hb' _ h'
      omega
  · rintro rfl
    exact ⟨fun i _ => hb' i,or_iff_not_imp_left.mpr fun h => ht' (by omega)⟩

end PlanarHgas.Circuits.FO
