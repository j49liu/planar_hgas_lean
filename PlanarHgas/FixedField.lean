import PlanarHgas.BitFields

/-! The fixed-degree binary language of Sections 2 and 5.

There are four signed integer blocks per exponent, two for each
component. Within each component, coefficients appear in increasing
order of the exponent of y, numerator before denominator. Each block
starts with its sign and continues with the same positive number of
magnitude bits, least significant bit first. Both signs of zero decode
to zero, and a zero denominator invalidates the whole input. -/

namespace PlanarHgas.FixedField
open BitWords GasInput

abbrev Coeff (d : ℕ) := Fin (d+1) → ℚ

def size (d m : ℕ) := (m+1) * (4*(d+1))

def width (d : ℕ) (w : Word) := w.length / (4*(d+1)) - 1

def slot (d : ℕ) (row : Bool) (i : ℕ) (den : Bool) :=
  2 * ((if row then d+1 else 0) + i) + den.toNat

theorem slot_lt {d : ℕ} (row den : Bool) (i : Fin (d+1)) :
    slot d row i.val den < 4*(d+1) := by
  cases row <;> cases den <;> simp [slot] <;> omega

def bitAt (w : Word) (j : ℕ) := w[j]?.getD false

def signed (s : Bool) (n : ℕ) : ℚ := if s then -(n : ℚ) else n

def integer (w : Word) (m j : ℕ) : ℚ :=
  signed (bitAt w ((m+1)*j))
    (magnitude (List.ofFn fun i : Fin m => bitAt w ((m+1)*j + (i.val+1))))

def coefficients (d m : ℕ) (w : Word) (row : Bool) : Coeff d := fun i =>
  integer w m (slot d row i.val false) / integer w m (slot d row i.val true)

def read (d : ℕ) (w : Word) : Option (Coeff d × Coeff d) :=
  let m := width d w
  if 0 < d ∧ 0 < m ∧ w.length = size d m ∧
      ∀ (row : Bool) (i : Fin (d+1)), integer w m (slot d row i.val true) ≠ 0 then
    some (coefficients d m w false, coefficients d m w true)
  else none

def hgas (d : ℕ) (w : Word) : Prop :=
  ∃ a b, read d w = some (a,b) ∧ GAS (field (dense d (realCoeffs a)) (dense d (realCoeffs b)))

theorem hgas_of_read {d : ℕ} {w : Word} {a b : Coeff d} (h : read d w = some (a,b)) :
    hgas d w ↔ GAS (field (dense d (realCoeffs a)) (dense d (realCoeffs b))) := by
  simp [hgas,h]

theorem width_of_size {d m : ℕ} {w : Word} (h : w.length = size d m) :
    width d w = m := by
  rw [width,h,size,Nat.mul_div_cancel _ (by positivity)]
  omega

theorem magnitude_bits {x m : ℕ} (hx : x < 2^m) :
    magnitude (List.ofFn fun i : Fin m => x.testBit i.val) = x := by
  induction m generalizing x with
  | zero => simp at hx; subst x; rfl
  | succ m ih =>
    rw [pow_succ] at hx
    have h := ih (x := x/2) (by omega)
    simp only [Nat.testBit_div_two] at h
    rw [List.ofFn_succ]
    change Nat.bit (x.testBit 0)
      (magnitude (List.ofFn fun i : Fin m => x.testBit (i.val+1))) = x
    rw [h, ← Nat.shiftRight_one, Nat.bit_testBit_zero_shiftRight_one]

abbrev Block := Bool × ℕ

def digit (b : Block) : ℕ → Bool
  | 0 => b.1
  | j+1 => b.2.testBit j

theorem integer_of_digits {w : Word} {m j : ℕ} {b : Block} (hb : b.2 < 2^m)
    (h : ∀ r ≤ m, bitAt w ((m+1)*j + r) = digit b r) :
    integer w m j = signed b.1 b.2 := by
  have he : (fun i : Fin m => bitAt w ((m+1)*j + (i.val+1))) =
      fun i : Fin m => b.2.testBit i.val := by
    funext i
    exact h _ i.isLt
  have h0 := h 0 (Nat.zero_le _)
  rw [Nat.add_zero,digit] at h0
  rw [integer, he, magnitude_bits hb, h0]

theorem read_of_digits {d m : ℕ} (hd : 0 < d) (hm : 0 < m) {w : Word}
    (hl : w.length = size d m) (b : Bool → Fin (d+1) → Bool → Block)
    (hb : ∀ row i den, (b row i den).2 < 2^m)
    (hu : ∀ row i, b row i true = (false,1))
    (h : ∀ row i den r, r ≤ m →
      bitAt w ((m+1)*slot d row i.val den + r) = digit (b row i den) r) :
    let c (row : Bool) : Coeff d := fun i => signed (b row i false).1 (b row i false).2
    read d w = some (c false, c true) := by
  intro c
  have he (row : Bool) (i : Fin (d+1)) (den : Bool) := integer_of_digits
    (hb row i den) (h row i den)
  have hden (row : Bool) (i : Fin (d+1)) : integer w m (slot d row i.val true) = 1 := by
    rw [he,hu]
    simp [signed]
  have hnum (row : Bool) : coefficients d m w row = c row := by
    funext i
    rw [coefficients, hden, div_one, he]
  simp [read,width_of_size hl,hd,hm,hl,hden,hnum]

end PlanarHgas.FixedField
