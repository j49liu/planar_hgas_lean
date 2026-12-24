import PlanarHgas.BitWords
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! Signed integers and unreduced rational inputs. A sign bit is followed
by at least one magnitude bit. Either sign of zero is allowed. -/

namespace PlanarHgas.BitWords

def intWord (z : ℤ) : Word := decide (z < 0) :: natWord z.natAbs

def readInt : Word → Option ℤ
  | [] => none
  | s :: w => (readNat w).map (fun n : ℕ => if s then -(n:ℤ) else (n:ℤ))

theorem readInt_intWord (z : ℤ) : readInt (intWord z) = some z := by
  simp only [intWord,readInt,readNat_natWord,Option.map_some,decide_eq_true_eq]
  split <;> congr 1 <;> omega

theorem length_intWord (z : ℤ) : (intWord z).length = z.natAbs.size + 2 := by
  rw [intWord,List.length_cons,length_natWord]

theorem magnitude_append_zero (w : Word) : magnitude (w ++ [false]) = magnitude w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (Nat.bit b) ih

theorem magnitude_bound (w : Word) : magnitude w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (magnitude w) < 2^(w.length+1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

theorem readInt_size {w : Word} {z : ℤ} (h : readInt w = some z) :
    z.natAbs.size + 1 ≤ w.length := by
  cases w with
  | nil => simp [readInt] at h
  | cons b w =>
    by_cases hw : w = []
    · simp [hw,readInt,readNat] at h
    · cases b <;> simp [readInt,readNat,hw] at h <;> subst z <;>
        simp [Nat.size_le.mpr (magnitude_bound w)]

def readRat (u v : Word) : Option ℚ := do
  let a ← readInt u
  let b ← readInt v
  if b = 0 then none else some ((a:ℚ) / b)

theorem readRat_spec {u v : Word} {q : ℚ} :
    readRat u v = some q ↔ ∃ a b, readInt u = some a ∧ readInt v = some b ∧
      b ≠ 0 ∧ (a:ℚ) / b = q := by
  cases ha : readInt u with
  | none => simp [readRat,ha]
  | some a =>
    cases hb : readInt v with
    | none => simp [readRat,ha,hb]
    | some b => by_cases h : b = 0 <;> simp [readRat,ha,hb,h]

theorem readRat_words (q : ℚ) :
    readRat (intWord q.num) (intWord q.den) = some q := by
  exact readRat_spec.mpr ⟨_,_,readInt_intWord _,readInt_intWord _,
    by exact_mod_cast q.den_ne_zero, Rat.num_div_den q⟩

def intBlocks (xs : List ℤ) := xs.map intWord
def readInts (xs : List Word) := xs.mapM readInt

theorem readInts_intBlocks (xs : List ℤ) : readInts (intBlocks xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    unfold readInts intBlocks at *
    simp [readInt_intWord,ih]

def ratBlocks : List ℚ → List Word
  | [] => []
  | q :: xs => intWord q.num :: intWord q.den :: ratBlocks xs

def readRats : List Word → Option (List ℚ)
  | [] => some []
  | [_] => none
  | u :: v :: xs => do
    let q ← readRat u v
    return q :: (← readRats xs)

theorem readRats_ratBlocks (xs : List ℚ) : readRats (ratBlocks xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih => simp [ratBlocks,readRats,readRat_words,ih]

theorem readRats_length {xs : List Word} {qs : List ℚ} (h : readRats xs = some qs) :
    xs.length = 2 * qs.length := by
  induction xs using readRats.induct generalizing qs with
  | case1 => simp [readRats] at h; subst qs; rfl
  | case2 => simp [readRats] at h
  | case3 u v xs ih =>
    cases hq : readRat u v with
    | none => simp [readRats,hq] at h
    | some q =>
      cases hy : readRats xs with
      | none => simp [readRats,hq,hy] at h
      | some ys =>
        simp [readRats,hq,hy] at h
        subst qs
        simp [ih hy]
        omega

end PlanarHgas.BitWords
