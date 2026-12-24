import PlanarHgas.DCount

/-! Find the first accepting index using counts of accepting prefixes.
The sentinel n denotes absence of an accepting index in [0,n). -/
namespace PlanarHgas.BitModel
open Finset
open scoped Classical

noncomputable def leastIndex (n : ℕ) (p : ℕ → Prop) : ℕ :=
  Nat.find (show ∃ j, j = n ∨ p j from ⟨n,Or.inl rfl⟩)

theorem least_spec (n : ℕ) (p : ℕ → Prop) :
    leastIndex n p = n ∨ p (leastIndex n p) := Nat.find_spec (show ∃ j, j = n ∨ p j from ⟨n,Or.inl rfl⟩)

theorem least_le (n : ℕ) (p : ℕ → Prop) :
    leastIndex n p ≤ n := Nat.find_min' _ (Or.inl rfl)

theorem least_le_of {n i : ℕ} {p : ℕ → Prop} (h : p i) :
    leastIndex n p ≤ i := Nat.find_min' _ (Or.inr h)

theorem lt_least {n i : ℕ} {p : ℕ → Prop} :
    i < leastIndex n p ↔ i < n ∧ ∀ j ≤ i, ¬p j := by
  constructor
  · intro h
    exact ⟨h.trans_le (least_le _ _),fun _ hj hp =>
      (not_lt_of_ge (least_le_of hp)) (hj.trans_lt h)⟩
  · rintro ⟨hi,h⟩
    rcases least_spec n p with he|he
    · rw [he]; exact hi
    exact lt_of_not_ge (fun hl => h _ hl he)

variable {A : Type} [Width A] [Codec A] [HasFuel A] {d : ℕ}
  {n : A → ℕ} {p : A → ℕ → Prop}

theorem DTime.first {f : A × ℕ → Bool} (hn : FP n) (hf : DTime d f)
    (he : ∀ a i, f (a,i) = true ↔ p a i) :
    DTime (d+1) (fun a => leastIndex (n a) (p a)) := by
  apply DTime.search hn (fun _ => least_le _ _)
  have hv := DTime.count ((FP.id (A := A × ℕ)).snd.nadd (.const 1))
    (hf.pre (FP.id.fst.fst.pair FP.id.snd))
  have hl := FP.id.snd.nlt (hn.comp (A := A × ℕ) FP.id.fst)
  apply ((DTime.fp hl).pair hv).map (FP.id.fst.and (FP.id.snd.neq (.const 0))) |>.congr
  rintro ⟨a,i⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,lt_least]
  apply and_congr_right
  intro _
  rw [votes,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [he]


theorem Gap.first {f : A × ℕ → ℤ} (hn : FP n) (hf : Gap f)
    (hpos : ∀ a i, 0 ≤ f (a,i)) (he : ∀ a i, f (a,i) = 0 ↔ ¬p a i) :
    DTime 1 (fun a => leastIndex (n a) (p a)) := by
  apply DTime.search hn (fun _ => least_le _ _)
  have hv := (Gap.sum ((FP.id (A := A × ℕ)).snd.nadd (.const 1))
    (hf.comp (FP.id.fst.fst.pair FP.id.snd))).level_one
  have hl := FP.id.snd.nlt (hn.comp (A := A × ℕ) FP.id.fst)
  apply ((DTime.fp hl).pair hv).map (FP.id.fst.and (FP.id.snd.ieq (.const 0))) |>.congr
  rintro ⟨a,i⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,lt_least]
  apply and_congr_right
  intro _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos a j)]
  simp [he]

end PlanarHgas.BitModel
