import PlanarHgas.DirectFacts

/-! A present port contributes its bit twice. An absent port contributes
one zero and one one. A separate guard handles zero fan-in. -/

namespace PlanarHgas.Circuits.FO.Relative
open BitWords FixedField

abbrev Ports := List (Option Bool)

def present (xs : Ports) : Word := xs.filterMap id

def padded (xs : Ports) : Word := xs.flatMap fun b => [b.getD false,b.getD true]

@[simp] theorem length_padded (xs : Ports) : (padded xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [padded] at *; omega

theorem count_padded (xs : Ports) :
    (padded xs).count true + (present xs).length = 2 * (present xs).count true + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [padded,present] at *; omega
    | some x => cases x <;> simp [padded,present] at * <;> omega

theorem majority_padded (xs : Ports) :
    majority (present xs) ↔
      (true ∈ present xs ∨ false ∈ present xs) ∧ majority (padded xs) := by
  have hc := count_padded xs
  have he : 0 < (present xs).length ↔ true ∈ present xs ∨ false ∈ present xs := by
    cases present xs with
    | nil => simp
    | cons b l => cases b <;> simp
  have hl : (present xs).length ≤ xs.length := List.length_filterMap_le id xs
  rw [majority,majority,← he,length_padded]
  omega

def slots (m : ℕ) (f : ℕ → Option Bool) : Ports := List.ofFn fun i : Fin (m+1) => f i.val

theorem mem_present (m : ℕ) (f : ℕ → Option Bool) (b : Bool) :
    b ∈ present (slots m f) ↔ ∃ j ≤ m, f j = some b := by
  rw [present,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨i.val,Nat.le_of_lt_succ i.isLt,hb⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨⟨i,Nat.lt_succ_of_le hi⟩,rfl⟩,h⟩

private theorem pair_bit (xs : Ports) (i : ℕ) (h : i < xs.length) :
    bitAt (padded xs) (2*i) = xs[i].getD false ∧
    bitAt (padded xs) (2*i+1) = xs[i].getD true := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [bitAt,padded]
    | succ i =>
      simpa [bitAt,padded,Nat.mul_succ] using ih i (by simpa using h)

theorem bit_padded (m : ℕ) (f : ℕ → Option Bool) (j : ℕ) :
    bitAt (padded (slots m f)) j = true ↔ ∃ i ≤ m,
      ((j = 2*i ∨ j = 2*i+1) ∧ f i = some true) ∨
        (j = 2*i+1 ∧ ¬(f i = some true ∨ f i = some false)) := by
  have pair (i : ℕ) (hi : i ≤ m) :
      bitAt (padded (slots m f)) (2*i) = (f i).getD false ∧
      bitAt (padded (slots m f)) (2*i+1) = (f i).getD true := by
    simpa only [slots,List.getElem_ofFn] using pair_bit (slots m f) i (by simp [slots,hi])
  constructor
  · intro h
    have hj : j < 2*(m+1) := by
      by_contra! ht
      rw [bitAt,List.getElem?_eq_none (by simp [slots,ht])] at h
      contradiction
    have hi : j/2 ≤ m := by omega
    refine ⟨j/2,hi,?_⟩
    obtain ⟨ha,hb⟩ := pair _ hi
    rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he|he
    · rw [← he,h] at ha
      cases hu : f (j/2) with
      | none => simp [hu] at ha
      | some b =>
        cases b
        · simp [hu] at ha
        · exact Or.inl ⟨Or.inl he,rfl⟩
    · rw [← he,h] at hb
      cases hu : f (j/2) with
      | none => exact Or.inr ⟨he,by simp⟩
      | some b =>
        cases b
        · simp [hu] at hb
        · exact Or.inl ⟨Or.inr he,rfl⟩
  · rintro ⟨i,hi,⟨rfl|rfl,h⟩|⟨rfl,h⟩⟩
    · rw [(pair i hi).1,h]; rfl
    · rw [(pair i hi).2,h]; rfl
    · rw [(pair i hi).2]
      cases h' : f i with
      | none => rfl
      | some b => cases b <;> simp [h'] at h

variable {A : Type} {Γ : Context A} {O : Language} {F : Facts}

theorem Test.onPorts (hs : Implements O) {m : A → ℕ} {f : A → ℕ → Option Bool}
    (hm : Term Γ m) (h : ∀ b : Bool, Test F O Γ.up (fun a => f a.1 a.2 = some b)) :
    Test F O Γ (fun a => FixedField.majority (present (slots (m a) (f a)))) := by
  simp only [majority_padded,mem_present]
  apply ((Test.ex hm (h true)).or (Test.ex hm (h false))).and
  apply Test.majority hs
  · simpa only [length_padded,slots,List.length_ofFn] using (Term.const 2).mul (hm.add (.const 1))
  simp only [bit_padded]
  apply Test.ex hm.fst
  have hi : Test F O Γ.up.up (fun a => a.1.2 = 2*a.2) :=
    .base (Form.eq Term.snd.fst ((Term.const 2).mul .snd)).bare
  have hj : Test F O Γ.up.up (fun a => a.1.2 = 2*a.2+1) :=
    .base (Form.eq Term.snd.fst (((Term.const 2).mul .snd).add (.const 1))).bare
  have he (b) := (h b).ren (Ren.fst Γ).up
  exact ((hi.or hj).and (he true)).or (hj.and ((he true).or (he false)).not)

end PlanarHgas.Circuits.FO.Relative
