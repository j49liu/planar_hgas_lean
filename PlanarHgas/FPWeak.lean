import PlanarHgas.FPRayFaces
import PlanarHgas.FPPosSLP

/-! The Lyapunov reduction to a single integer straight-line program. -/
namespace PlanarHgas.BitModel
open BitWords Slp Slp.Emit

/-- Append one gate computing one minus the output of a valid program. -/
def complement (w : Word) : Word :=
  let l := (unpack w).getD []
  pack (l ++ [Compiler.encode (Compiler.tag .sub,0,l.length)])

theorem complement_fp : FP complement := by
  have h := unpack_fp.getD (.const [])
  exact pack_fp.comp (h.snoc (Compiler.encode_fp.comp
    ((FP.const (Compiler.tag .sub)).pair ((FP.const 0).pair h.length))))

theorem complement_eq {n : ℕ} (p : Program n) :
    complement (programBits p) = programBits (nonpositive p) := by
  rw [← Compiler.serialize_raw,← Compiler.serialize_raw,nonpositive,Compiler.raw_step,
    complement,Compiler.serialize,Compiler.serialize,unpack_pack,Option.getD_some,
    List.length_map,Compiler.raw_length,List.map_append]
  rfl

theorem weakProgram_fp : FP (fun t : Lists => weakProgram t.1 t.2) := by
  have h := DenseRat.Binary.hermite_fp
  have hg := denseQuery_fp.comp ((h.snd.pair h.fst).pair (FP.const (-1)))
  apply (complement_fp.comp hg).congr
  intro t
  rw [complement_eq]
  rfl

def weakChart (t : FieldLists) : Word :=
  (rotationLists t).elim
    (if stabilityFaces t then programBits Program.one else zeroProgram)
    (fun p => weakProgram p.1 p.2)

theorem weakChart_fp : FP weakChart := by
  unfold weakChart
  have h := stabilityFaces_fp.cond (FP.const (programBits Program.one)) (FP.const zeroProgram)
  apply ((rotationLists_fp.mapOption weakProgram_fp).getD h).congr
  intro t
  cases rotationLists t <;> rfl


theorem weakChart_arrays (g : FieldData) : weakChart (arrays g) = stabilityProgram g := by
  rw [weakChart,rotation_arrays,stabilityFaces_arrays,stabilityProgram]
  cases rotation g with
  | none => rfl
  | some r => cases r; rfl

theorem hlsToProgram_fp : FP hlsToProgram := by
  apply (processField_fp zeroProgram weakChart_fp).congr
  intro w
  unfold hlsToProgram
  cases readField w with
  | none => rfl
  | some g => exact weakChart_arrays g

theorem hls_reduces_posSLP : Reduces hls posSLP :=
  ⟨hlsToProgram,hlsToProgram_fp,hlsToProgram_spec⟩

end PlanarHgas.BitModel
