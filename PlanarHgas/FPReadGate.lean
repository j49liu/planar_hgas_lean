import PlanarHgas.FPWeightedInput
import PlanarHgas.FPInstructions

/-! Decode the three integer opcodes and reject a division opcode.
The remaining two blocks contain binary register references. -/
namespace PlanarHgas.BitModel
open Slp Slp.Emit BitWords Compiler
open private readOp decodeGate from PlanarHgas.EmitBits

def fields (g : Instruction) : RatGate := (tag g.1,g.2)

theorem readOp_fp : FP (fun w => (readOp w).map tag) := by
  have a : FP (fun w : Word => w[0]?.getD false) :=
    (FP.id.getElem? (.const 0)).getD (.const false)
  have b : FP (fun w : Word => w[1]?.getD false) :=
    (FP.id.getElem? (.const 1)).getD (.const false)
  apply (((FP.id.length.neq (.const 2)).and (a.and b).not).cond
    (a.pair b).some (.const none)).congr
  rintro (_|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩)
  · rfl
  · cases x <;> rfl
  · cases x <;> cases y <;> rfl
  · simp; cases x <;> cases y <;> rfl

def three : List Word → Option (Word × Word × Word)
  | [x,y,z] => some (x,y,z)
  | _ => none

theorem three_fp : FP three := by
  have h : FP (fun t : (Word × Word × Word) × List Word =>
      if t.2.length = 0 then some t.1 else none) := by
    apply ((FP.id.snd.length.neq (.const 0)).cond FP.id.fst.some (.const none)).congr
    simp
  apply (firstThree_fp.bind h).congr
  rintro (_|⟨x,_|⟨y,_|⟨z,_|⟨u,l⟩⟩⟩⟩) <;> rfl


theorem decodeGate_fp : FP (fun w => (decodeGate w).map fields) := by
  have h := (readOp_fp.comp (A := Word × Word × Word) FP.id.fst).zipOption
    ((FP.readNat.comp FP.id.snd.fst).zipOption (FP.readNat.comp FP.id.snd.snd))
  apply ((unpack_fp.bind three_fp).bind h).congr
  intro w
  unfold decodeGate
  cases unpack w with
  | none => rfl
  | some l =>
    rcases l with _|⟨x,_|⟨y,_|⟨z,_|⟨u,l⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp [three]
      cases readOp x <;> cases readNat y <;> cases readNat z <;> rfl
    · rfl

theorem decodeList_fp : FP (fun l : List Word => (l.mapM decodeGate).map (List.map fields)) := by
  apply decodeGate_fp.mapM.congr
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons,List.mapM_cons,ih]
    cases decodeGate x <;> cases l.mapM decodeGate <;> rfl

end PlanarHgas.BitModel
