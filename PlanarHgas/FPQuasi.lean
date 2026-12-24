import PlanarHgas.FPFields
import PlanarHgas.BitQuasiOdd

/-! Inserting homogeneous fields into weighted homogeneous families. -/
namespace PlanarHgas.BitModel
open BitWords

def writeQuasi (t : ℕ × ℕ × FieldLists) : Word :=
  pack (natWord t.1 :: natWord t.2.1 :: natWord t.2.2.1 ::
    ratBlocks (t.2.2.2.1 ++ t.2.2.2.2))

theorem writeQuasi_fp : FP writeQuasi :=
  pack_fp.comp ((FP.natWord.comp FP.id.fst).cons ((FP.natWord.comp FP.id.snd.fst).cons
    ((FP.natWord.comp FP.id.snd.snd.fst).cons
      (FP.ratBlocks.comp (FP.id.snd.snd.snd.fst.append FP.id.snd.snd.snd.snd)))))

theorem gasToQuasi_fp : FP gasToQuasi := by
  have h : FP (fun x : FieldLists =>
      writeQuasi (1,1,x.1-1,x.2.1.reverse,x.2.2.reverse)) :=
    writeQuasi_fp.comp ((FP.const 1).pair ((FP.const 1).pair
      ((FP.id.fst.nsub (.const 1)).pair (FP.id.snd.fst.reverse.pair FP.id.snd.snd.reverse))))
  apply (processField_fp [] h).congr
  intro w
  unfold gasToQuasi
  cases readField w <;> rfl

theorem hgas_reduces_qhgas : Reduces hgas qhgas :=
  ⟨gasToQuasi,gasToQuasi_fp,gasToQuasi_spec⟩


def inflateLists (t : ℕ × ℕ × FieldLists) : Word :=
  let p := t.1
  let q := t.2.1
  let x := t.2.2
  writeQuasi (p,q,p*q*(x.1+1)-(p+q),
    (x.2.1.map (fun z : ℚ => z / q)).reverse,(x.2.2.map (fun z : ℚ => z / p)).reverse)

theorem inflateLists_fp : FP inflateLists :=
  writeQuasi_fp.comp (FP.id.fst.pair (FP.id.snd.fst.pair
    ((((FP.id.fst.nmul FP.id.snd.fst).nmul (FP.id.snd.snd.fst.nadd (.const 1))).nsub
      (FP.id.fst.nadd FP.id.snd.fst)).pair
      ((FP.id.snd.snd.snd.fst.mapWith (FP.id.snd.qdiv FP.id.fst.snd.fst.toRat)).reverse.pair
        (FP.id.snd.snd.snd.snd.mapWith (FP.id.snd.qdiv FP.id.fst.fst.toRat)).reverse))))

theorem gasToType_fp (p q : ℕ) : FP (gasToType p q) := by
  apply (processField_fp [] (inflateLists_fp.comp
    ((FP.const p).pair ((FP.const q).pair FP.id)))).congr
  intro w
  unfold gasToType
  cases readField w with
  | none => rfl
  | some h =>
    simp only [Option.elim_some,inflateLists,writeQuasi,arrays,quasiBits,inflate,List.map_ofFn,
      Function.comp_def]

end PlanarHgas.BitModel
