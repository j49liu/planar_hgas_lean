import PlanarHgas.EmitListing
import PlanarHgas.BitWords
import Mathlib.Data.Nat.Size

/-! Binary encoding for integer straight-line programs. Each packed
instruction contains an opcode and two absolute register numbers. The
implicit initial register is 1. No output register number is needed. -/

namespace PlanarHgas.Slp.Emit
open PlanarHgas.BitWords

private def opcode : Op → Word
  | .add => [false,false]
  | .sub => [false,true]
  | .mul => [true,false]

private def readOp : Word → Option Op
  | [false,false] => some .add
  | [false,true] => some .sub
  | [true,false] => some .mul
  | _ => none

private def encodeGate (g : Instruction) : Word :=
  pack [opcode g.1, natWord g.2.1, natWord g.2.2]

private def decodeGate (w : Word) : Option Instruction := do
  let [op,i,j] ← unpack w | none
  let o ← readOp op
  let u ← readNat i
  let v ← readNat j
  pure (o,u,v)

private theorem decode_encode (g : Instruction) : decodeGate (encodeGate g) = some g := by
  obtain ⟨op,i,j⟩ := g
  cases op <;> simp [decodeGate, encodeGate, unpack_pack, opcode, readOp, readNat_natWord]

private theorem decode_gates (xs : List Instruction) :
    (xs.map encodeGate).mapM decodeGate = some xs := by
  induction xs with
  | nil => rfl
  | cons g xs ih => simp [List.mapM_cons, decode_encode, ih]

def programBits {n : ℕ} (p : Program n) : Word :=
  pack ((listing p).map encodeGate)

/-- Reject bad framing, unknown opcodes, malformed address words,
and references outside the registers available at that instruction. -/
def readProgram (w : Word) : Option (Σ n, Program n) := do
  let words ← unpack w
  let xs ← words.mapM decodeGate
  readListing xs

def posSLP (w : Word) : Prop :=
  ∃ p, readProgram w = some p ∧ p.2.positive

variable {n : ℕ}

theorem readProgram_programBits (p : Program n) : readProgram (programBits p) = some ⟨n,p⟩ := by
  rw [programBits, readProgram, unpack_pack]
  change (((listing p).map encodeGate).mapM decodeGate >>= readListing) = _
  rw [decode_gates]
  exact read_listing p

theorem posSLP_programBits (p : Program n) : posSLP (programBits p) ↔ p.positive := by
  simp [posSLP, readProgram_programBits]

private theorem gate_bound (g : Instruction) :
    (encodeGate g).length ≤ instructionBits g + 7 := by
  have hi : g.2.1.size ≤ g.2.1.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  have hj : g.2.2.size ≤ g.2.2.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  have ho : (opcode g.1).length = 2 := by cases g.1 <;> rfl
  simp only [encodeGate, length_pack, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, length_natWord, ho, instructionBits]
  omega

private theorem gates_bound (xs : List Instruction) :
    ((xs.map encodeGate).map List.length).sum ≤ listingBits xs + 7 * xs.length := by
  unfold listingBits
  induction xs with
  | nil => simp
  | cons g xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hg := gate_bound g
    omega

theorem programBits_bound (p : Program n) :
    (programBits p).length ≤ 2 * (n * (4 * n + 8)) + 15 * n := by
  rw [programBits, length_pack, List.length_map, listing_length]
  have h := gates_bound (listing p)
  rw [listing_length] at h
  have h' := listing_bits p
  omega

/-- The exact integer decision word and its bit bound for either orientation. -/
theorem dense_posSLP {d a : List ℤ} {σ : ℤ} (hv : (input d a).valid)
    (hs : ((DenseRat.intPoly d).map (algebraMap ℤ ℂ)).Separable) (hσ : σ = 1 ∨ σ = -1) :
    let w := programBits (denseQuery d a σ).2
    let N := gateBound (listBits d + listBits a)
    w.length ≤ 2 * (N * (4 * N + 8)) + 15 * N ∧
      (0 < (σ : ℝ) * (input d a).value ↔ posSLP w) := by
  intro w N
  have hn := denseQuery_bound hv hs hσ
  refine ⟨(programBits_bound _).trans ?_, (denseQuery_spec hv hs hσ).2.trans
    (posSLP_programBits _).symm⟩
  unfold N
  gcongr

end PlanarHgas.Slp.Emit
