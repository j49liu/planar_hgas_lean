import PlanarHgas.FOClassification

/-! Bit-serial routines for the direct-connection test. A scan reads
the low bits first. Selection keeps alternate bits in a second buffer
and swaps the roles of the buffers on each pass. The total number
of cells visited stays linear even for an out-of-range BIT query. -/

namespace PlanarHgas.Circuits.FO.Serial

open BitWords FixedField

def alternate (b : Bool) : Word → Word
  | [] => []
  | [a] => if b then [] else [a]
  | a::c::xs => (if b then c else a) :: alternate b xs

theorem alternate_bound (b : Bool) (xs : Word) :
    2*(alternate b xs).length ≤ xs.length+1 := by
  induction xs using alternate.induct b with
  | case1 => simp [alternate]
  | case2 a _ | case3 a _ => cases b <;> simp [alternate]
  | case4 a c xs ih => simp only [alternate,List.length_cons]; omega

theorem bit_alternate (b : Bool) (xs : Word) (i : ℕ) :
    bitAt (alternate b xs) i = bitAt xs (2*i+b.toNat) := by
  induction xs using alternate.induct b generalizing i with
  | case1 => simp [alternate,bitAt]
  | case2 a _ | case3 a _ =>
    cases i with
    | zero => cases b <;> simp [alternate,bitAt]
    | succ i =>
      have h : 1 ≤ 2*(i+1)+b.toNat := by omega
      rw [bitAt,bitAt,List.getElem?_eq_none (by simpa using h : [a].length ≤ _),
        List.getElem?_eq_none (by have := alternate_bound b [a]; simp at this; omega)]
  | case4 a c xs ih =>
    cases i with
    | zero => cases b <;> simp [alternate,bitAt]
    | succ i =>
      rw [alternate,show 2*(i+1)+b.toNat = 2*i+b.toNat+1+1 by omega]
      simpa only [bitAt,List.getElem?_cons_succ] using ih i

/-- The charge counts the input bits scanned in each pass, including
one step for the address bit and one for the final output. -/
def lookup (xs : Word) : Word → Bool × ℕ
  | [] => (xs.headD false,1)
  | b::ys =>
    let r := lookup (alternate b xs) ys
    (r.1,xs.length+1+r.2)

theorem lookup_spec (xs ys : Word) :
    (lookup xs ys).1 = bitAt xs (magnitude ys) ∧
      (lookup xs ys).2 ≤ 2*xs.length + 2*ys.length + 1 := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp [lookup,bitAt,magnitude]
  | cons b ys ih =>
    obtain ⟨h,ht⟩ := ih (alternate b xs)
    rw [lookup]
    constructor
    · simp [h,bit_alternate,magnitude,Nat.bit_val]
    · have := alternate_bound b xs
      simp only [List.length_cons]
      omega

theorem magnitude_bit (xs : Word) (i : ℕ) :
    bitAt xs i = (magnitude xs).testBit i := by
  induction xs generalizing i with
  | nil => simp [bitAt,magnitude]
  | cons x xs ih =>
    cases i with
    | zero => cases x <;> simp [bitAt,magnitude,Nat.bit_val]
    | succ i =>
      rw [Nat.testBit_add_one]
      have he : magnitude (x :: xs) / 2 = magnitude xs := by
        simp only [magnitude,List.foldr_cons,Nat.bit_val]
        have := Bool.toNat_le x
        omega
      rw [he]
      exact ih i

def nextBorrow (a b c : Bool) := if a = b then c else b

/-- Subtract the second register from the first with a one-bit
borrow state. The returned flag tests whether the first is smaller. -/
def borrow (c : Bool) : Word → Word → Bool × ℕ
  | [], [] => (c,1)
  | [], b::ys =>
    let r := borrow (b || c) [] ys
    (r.1,1+r.2)
  | a::xs, [] =>
    let r := borrow (!a && c) xs []
    (r.1,1+r.2)
  | a::xs, b::ys =>
    let r := borrow (nextBorrow a b c) xs ys
    (r.1,1+r.2)

theorem borrow_spec (c : Bool) (xs ys : Word) :
    ((borrow c xs ys).1 = true ↔ magnitude xs < magnitude ys ∨
      (magnitude xs = magnitude ys ∧ c = true)) ∧
    (borrow c xs ys).2 ≤ xs.length+ys.length+1 := by
  induction c, xs, ys using borrow.induct with
  | case1 c => simp [borrow]
  | case2 c b ys ih =>
    rcases ih with ⟨h,ht⟩
    rw [borrow]
    constructor
    · simp only [h,magnitude,List.foldr_nil,List.foldr_cons,Nat.bit_val]
      cases b <;> cases c <;> simp <;> omega
    · simp only [List.length_cons] at *; omega
  | case3 c a xs ih =>
    rcases ih with ⟨h,ht⟩
    rw [borrow]
    constructor
    · simp only [h,magnitude,List.foldr_nil,List.foldr_cons,Nat.bit_val]
      cases a <;> cases c <;> simp
    · simp only [List.length_cons] at *; omega
  | case4 c a xs b ys ih =>
    rcases ih with ⟨h,ht⟩
    rw [borrow]
    constructor
    · simp only [h,magnitude,List.foldr_cons,Nat.bit_val]
      cases a <;> cases b <;> cases c <;> simp [nextBorrow] <;> omega
    · simp only [List.length_cons] at *; omega

end PlanarHgas.Circuits.FO.Serial
