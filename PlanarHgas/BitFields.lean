import PlanarHgas.BitNumbers
import PlanarHgas.GasReduction

/-! Decoders for the variable-degree problems HGAS₂ and INTSIGN.
We frame one degree block and two rational lists for a field. For an
integral, the first block counts the numerator slots and all coefficients
are signed integers. Empty polynomial lists represent zero. -/

namespace PlanarHgas.BitWords
open DenseRat GasInput

abbrev FieldData := Σ n : ℕ, (Fin (n+1) → ℚ) × (Fin (n+1) → ℚ)

def fieldBits (h : FieldData) : Word :=
  pack (natWord h.1 :: ratBlocks (List.ofFn h.2.1 ++ List.ofFn h.2.2))

def splitField (n : ℕ) (xs : List ℚ) : Option FieldData :=
  if h : 0 < n ∧ xs.length = 2*(n+1) then
    some ⟨n, fun i => xs[i.val]'(by omega), fun i => xs[n+1+i.val]'(by omega)⟩
  else none

def readField (w : Word) : Option FieldData := do
  let k :: ys ← unpack w | none
  let n ← readNat k
  let xs ← readRats ys
  splitField n xs

theorem splitField_ofFn {n : ℕ} (hn : 0 < n) (a b : Fin (n+1) → ℚ) :
    splitField n (List.ofFn a ++ List.ofFn b) = some ⟨n,a,b⟩ := by
  have hl : (List.ofFn a ++ List.ofFn b).length = 2*(n+1) := by simp; omega
  rw [splitField,dif_pos ⟨hn,hl⟩]
  congr 3
  · funext i
    rw [List.getElem_append_left (by simp; omega),List.getElem_ofFn]
  · funext i
    rw [List.getElem_append_right (by simp),List.getElem_ofFn]
    congr 1
    ext
    simp

theorem readField_fieldBits {h : FieldData} (hn : 0 < h.1) :
    readField (fieldBits h) = some h := by
  obtain ⟨n,a,b⟩ := h
  simp [fieldBits,readField,unpack_pack,readNat_natWord,
    readRats_ratBlocks,splitField_ofFn (n := n) hn,-List.ofFn_succ]

def pairBits (p : List ℤ × List ℤ) : Word :=
  pack (natWord p.1.length :: intBlocks (p.1 ++ p.2))

def readPair (w : Word) : Option (List ℤ × List ℤ) := do
  let k :: ys ← unpack w | none
  let n ← readNat k
  let xs ← readInts ys
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

theorem readPair_pairBits (p : List ℤ × List ℤ) : readPair (pairBits p) = some p := by
  simp [readPair,pairBits,unpack_pack,readNat_natWord,readInts_intBlocks]

theorem readField_size {w : Word} {h : FieldData} (he : readField w = some h) :
    0 < h.1 ∧ 2*h.1 + 2 ≤ w.length := by
  cases hu : unpack w with
  | none => simp [readField,hu] at he
  | some ys =>
    cases ys with
    | nil => simp [readField,hu] at he
    | cons k ys =>
      cases hn : readNat k with
      | none => simp [readField,hu,hn] at he
      | some n =>
        cases hx : readRats ys with
        | none => simp [readField,hu,hn,hx] at he
        | some xs =>
          simp [readField,hu,hn,hx,splitField] at he
          have hs := readRats_length hx
          rw [← pack_unpack hu,length_pack,List.length_cons]
          obtain ⟨⟨hp,hl⟩,rfl⟩ := he
          dsimp
          omega

def fieldGas (h : FieldData) : Prop :=
  GAS (field (dense h.1 (realCoeffs h.2.1)) (dense h.1 (realCoeffs h.2.2)))

def hgas (w : Word) : Prop := ∃ h, readField w = some h ∧ fieldGas h

def intsign (w : Word) : Prop := ∃ p, readPair w = some p ∧ (pair p).accepts

theorem intsign_pairBits (p : List ℤ × List ℤ) :
    intsign (pairBits p) ↔ (pair p).accepts := by simp [intsign,readPair_pairBits]

theorem hgas_fieldBits {h : FieldData} (hd : 0 < h.1) :
    hgas (fieldBits h) ↔ fieldGas h := by simp [hgas,readField_fieldBits hd]

/-- A decoding failure maps to a fixed valid no-instance. -/
def gasToIntegral (w : Word) : Word :=
  match readField w with
  | none => pairBits (fixedPair false)
  | some h => pairBits (GasInput.reduce h.2.1 h.2.2)

theorem gasToIntegral_spec (w : Word) : hgas w ↔ intsign (gasToIntegral w) := by
  cases he : readField w with
  | none => simp [hgas,he,gasToIntegral,intsign_pairBits,(fixed_spec false).2]
  | some h =>
    simp only [hgas,he,Option.some.injEq,exists_eq_left',gasToIntegral,intsign_pairBits]
    exact (GasInput.reduce_spec h.2.1 h.2.2 (readField_size he).1).2

end PlanarHgas.BitWords
