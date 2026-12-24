import PlanarHgas.FPNumbers
import PlanarHgas.BitFields

/-!
# Bit-costed splitting and serialization of integer polynomial pairs

`length_fp`, `splitAt_fp`, `FP.length`, `FP.take` and `FP.drop` are
general list operations. Their loops use the actual list as fuel,
including for an out-of-range binary index.
-/

namespace PlanarHgas.BitModel
open BitWords Polynomial

variable {A B : Type} [Width A] [Width B]

theorem length_fp : FP (List.length (α := A)) := by
  let step := fun (_ : A) (n : ℕ) => n+1
  have he (l : List A) : l.foldr step 0 = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons,ih]; rfl
  apply (FP.foldr (z := 0) (f := step) (FP.id.snd.nadd (.const 1)) (X+1) ?_).congr he
  intro l
  rw [he,bits_nat,eval_add,eval_X,eval_one]
  exact Nat.add_le_add_right ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (length_le l)) _

theorem FP.length {f : B → List A} (hf : FP f) :
    FP (fun a => (f a).length) := length_fp.comp hf

private def splitStep (t : (ℕ × List A) × A × List A × List A) : List A × List A :=
  let (a,x,l,r) := t
  if r.length < a.2.length-a.1 then (l,x::r) else (x::l,r)

private theorem splitStep_fp : FP (splitStep (A := A)) := by
  have h : FP (fun t : (ℕ × List A) × A × List A × List A =>
      decide (t.2.2.2.length < t.1.2.length-t.1.1)) :=
    FP.id.snd.snd.snd.length.nlt (FP.id.fst.snd.length.nsub FP.id.fst.fst)
  apply (h.cond (FP.id.snd.snd.fst.pair (FP.id.snd.fst.cons FP.id.snd.snd.snd))
    ((FP.id.snd.fst.cons FP.id.snd.snd.fst).pair FP.id.snd.snd.snd)).congr
  rintro ⟨a,x,l,r⟩
  simp [splitStep]

omit [Width A] in
private theorem splitStep_eq (t : ℕ × List A) (xs : List A) :
    fold splitStep t ([],[]) xs =
    (xs.take (xs.length - (t.2.length-t.1)),xs.drop (xs.length - (t.2.length-t.1))) := by
  induction xs with
  | nil => simp [fold]
  | cons x xs ih =>
    change splitStep (t,x,fold splitStep t ([],[]) xs) = _
    rw [ih,splitStep,List.length_cons,List.length_drop]
    by_cases h : xs.length < t.2.length - t.1
    · rw [if_pos (by omega),show xs.length-(t.2.length-t.1) = 0 by omega,
        show xs.length+1-(t.2.length-t.1) = 0 by omega]
      rfl
    · rw [if_neg (by omega),
        show xs.length+1-(t.2.length-t.1) = xs.length-(t.2.length-t.1)+1 by omega]
      rfl

theorem splitAt_fp : FP (fun t : ℕ × List A => (t.2.take t.1,t.2.drop t.1)) := by
  have h : FP (fun t : ℕ × List A => fold splitStep t ([],[]) t.2) := by
    apply FP.reduce FP.id.snd (.const _) splitStep_fp X
    rintro ⟨n,l⟩ xs hx
    rw [splitStep_eq,bits_pair,← bits_append,List.take_append_drop,eval_X,bits_pair]
    exact (bits_suffix hx).trans (Nat.le_add_left ..)
  apply h.congr
  rintro ⟨n,l⟩
  rw [splitStep_eq]
  by_cases hn : n ≤ l.length
  · rw [show l.length - (l.length - n) = n by omega]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hn), List.take_of_length_le (le_of_not_ge hn),
      List.drop_eq_nil_of_le (le_of_not_ge hn)]

theorem FP.take {f : B → List A} {n : B → ℕ} (hf : FP f) (hn : FP n) :
    FP (fun a => (f a).take (n a)) := (splitAt_fp.comp (hn.pair hf)).fst

theorem FP.drop {f : B → List A} {n : B → ℕ} (hf : FP f) (hn : FP n) :
    FP (fun a => (f a).drop (n a)) := (splitAt_fp.comp (hn.pair hf)).snd

theorem pairBits_fp : FP pairBits :=
  pack_fp.comp ((FP.natWord.comp FP.id.fst.length).cons
    (FP.intBlocks.comp (FP.id.fst.append FP.id.snd)))

theorem readPair_fp : FP readPair := by
  have hs : FP (fun t : ℕ × List ℤ =>
      if t.1 ≤ t.2.length then some (t.2.take t.1,t.2.drop t.1) else none) := by
    apply ((FP.id.fst.nle FP.id.snd.length).cond splitAt_fp.some (.const none)).congr
    intro t
    simp
  have hp : FP (fun t : Word × List Word =>
      (readNat t.1).bind (fun n => (readInts t.2).map (fun xs => (n,xs)))) :=
    (FP.readNat.comp FP.id.fst).zipOption (FP.readInts.comp FP.id.snd)
  apply ((unpack_fp.bind FP.id.uncons).bind (hp.bind hs)).congr
  intro w
  unfold readPair
  cases unpack w with
  | none => rfl
  | some xs =>
    cases xs with
    | nil => rfl
    | cons k ys =>
      simp [uncons]
      cases readNat k <;> cases readInts ys <;> rfl

end PlanarHgas.BitModel
