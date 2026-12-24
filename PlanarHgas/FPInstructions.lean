import PlanarHgas.FPEmitCode

/-! Binary serialization and a uniform size bound for integer instructions. -/
namespace PlanarHgas.BitModel
open Slp BitWords
open private listing_step from PlanarHgas.EmitListing
open private opcode encodeGate from PlanarHgas.EmitBits

namespace Compiler

def tag : Op → Bool × Bool
  | .add => (false,false)
  | .sub => (false,true)
  | .mul => (true,false)

def raw {n : ℕ} (p : Program n) : List RatGate :=
  (Emit.listing p).map (fun i => (tag i.1,i.2))

@[simp] theorem raw_length {n : ℕ} (p : Program n) : (raw p).length = n := by
  simp [raw,Emit.listing_length]

@[simp] theorem raw_step {n : ℕ} (p : Program n) (op : Op) (i j : Fin (n+1)) :
    raw (p.step op i j) = raw p ++ [(tag op,i.val,j.val)] := by
  simp [raw,listing_step]

def encode (t : RatGate) : Word :=
  pack [[t.1.1,t.1.2],natWord t.2.1,natWord t.2.2]

theorem encode_fp : FP encode :=
  pack_fp.comp ((FP.id.fst.fst.cons (FP.id.fst.snd.cons (.const []))).cons
    ((FP.natWord.comp FP.id.snd.fst).cons ((FP.natWord.comp FP.id.snd.snd).cons (.const []))))


def serialize (l : List RatGate) := pack (l.map encode)

theorem serialize_fp : FP serialize := pack_fp.comp encode_fp.map

theorem serialize_raw {n : ℕ} (p : Program n) : serialize (raw p) = Emit.programBits p := by
  unfold serialize raw Emit.programBits
  rw [List.map_map]
  apply congrArg pack
  apply List.map_congr_left
  rintro ⟨op,i,j⟩ _
  cases op <;> rfl

theorem addr_bound {n : ℕ} (i : Fin (n+1)) : bits i.val ≤ n + 1 :=
  Nat.add_le_add_right ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_of_lt_succ i.isLt)) _

theorem raw_bits {n : ℕ} (p : Program n) : bits (raw p) ≤ n*(2*n+5) := by
  induction p with
  | one => exact le_rfl
  | @step n p op i j ih =>
    have hi := addr_bound i
    have hj := addr_bound j
    simp only [raw_step,bits_append,bits_cons,bits_pair,bits_nil,
      show bits (tag op) = 2 by rfl]
    nlinarith

end Compiler

theorem FP.snoc {A B : Type} [Width A] [Width B] {f : A → List B} {g : A → B}
    (hf : FP f) (hg : FP g) : FP (fun t => f t ++ [g t]) :=
  hf.append (hg.cons (.const []))

end PlanarHgas.BitModel
