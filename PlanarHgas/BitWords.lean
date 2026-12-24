import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Binary framing for the variable-degree decision problems. Each data
bit is preceded by 1 and each block ends with 0. Numerical blocks use
least significant bit first. Padding by zeros does not change the value. -/

namespace PlanarHgas.BitWords
abbrev Word := List Bool

def frame : Word → Word
  | [] => [false]
  | b :: w => true :: b :: frame w

def pack : List Word → Word
  | [] => []
  | a :: xs => frame a ++ pack xs

def unpack : Word → Option (List Word)
  | [] => some []
  | false :: xs => (unpack xs).map ([] :: ·)
  | [true] => none
  | true :: b :: xs => match unpack xs with
    | some (a :: as) => some ((b :: a) :: as)
    | _ => none

private theorem unpack_frame (a w : Word) (xs : List Word) (h : unpack w = some xs) :
    unpack (frame a ++ w) = some (a :: xs) := by
  induction a with
  | nil => simp [frame,unpack,h]
  | cons b a ih => simp [frame,unpack,ih]

theorem unpack_pack (xs : List Word) : unpack (pack xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact unpack_frame a _ xs ih

theorem pack_unpack {w : Word} {xs : List Word} (h : unpack w = some xs) :
    pack xs = w := by
  induction w using unpack.induct generalizing xs with
  | case1 => simp [unpack] at h; subst xs; rfl
  | case2 ys ih =>
    rw [unpack] at h
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [pack,frame,ih hl]
  | case3 => simp [unpack] at h
  | case4 b ys a as ha ih =>
    simp only [unpack,ha,Option.some.injEq] at h
    subst xs
    have ht := ih ha
    simp [pack,frame] at ht ⊢
    exact ht
  | case5 b ys hn _ =>
    rw [unpack] at h
    split at h
    · exact (hn _ _ (by assumption)).elim
    · contradiction

theorem length_frame (a : Word) : (frame a).length = 2*a.length+1 := by
  induction a with
  | nil => rfl
  | cons b a ih => simp [frame,ih]; omega

theorem length_pack (xs : List Word) :
    (pack xs).length = 2 * (xs.map List.length).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [pack,length_frame,ih]; omega

def magnitude (w : Word) := w.foldr Nat.bit 0

def natWord (n : ℕ) : Word := n.bits ++ [false]

def readNat (w : Word) : Option ℕ := if w.isEmpty then none else some (magnitude w)

theorem length_natWord (n : ℕ) : (natWord n).length = n.size + 1 := by
  simp [natWord,Nat.size_eq_bits_len]

theorem magnitude_natWord (n : ℕ) : magnitude (natWord n) = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    unfold natWord
    rw [Nat.bits_append_bit n b h]
    exact congrArg (Nat.bit b) ih

theorem readNat_natWord (n : ℕ) : readNat (natWord n) = some n := by
  rw [readNat,magnitude_natWord]
  simp [natWord]

end PlanarHgas.BitWords
