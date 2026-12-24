import PlanarHgas.FPBezout
import PlanarHgas.FPQuasi
import PlanarHgas.FPLogic
import PlanarHgas.FPIndex

/-! Decoding weights in binary. The polynomial-time slot count uses the
Bézout coefficient without enumerating either weight. -/
namespace PlanarHgas.BitModel
open Quasi.Input BitWords

abbrev Weighted := Header × List ℚ × List ℚ

def data (t : Weighted) : Data := ⟨t.1.1,t.1.2.1,t.1.2.2,t.2.1,t.2.2⟩

def unpackData (h : CheckedQuasi) : Weighted :=
  ((h.val.p,h.val.q,h.val.δ),h.val.left,h.val.right)

theorem data_unpack (h : CheckedQuasi) : data (unpackData h) = h.val := rfl

def leftCount (t : Header) := slots t.1 t.2.1 (t.1+t.2.2)
def rightCount (t : Header) := slots t.1 t.2.1 (t.2.1+t.2.2)

theorem leftCount_fp : FP leftCount :=
  slots_fp.comp (FP.id.fst.pair (FP.id.snd.fst.pair (FP.id.fst.nadd FP.id.snd.snd)))

theorem rightCount_fp : FP rightCount :=
  slots_fp.comp (FP.id.fst.pair (FP.id.snd.fst.pair (FP.id.snd.fst.nadd FP.id.snd.snd)))

theorem validWeight_fp : FP (fun t : Weighted => decide (data t).Valid) := by
  have hp : FP (fun t : Weighted => t.1.1) := FP.id.fst.fst
  have hq : FP (fun t : Weighted => t.1.2.1) := FP.id.fst.snd.fst
  have hc := (natGcd_fp.comp (hp.pair hq)).neq (.const 1)
  have hl := (FP.id (A := Weighted)).snd.fst.length.neq (leftCount_fp.comp FP.id.fst)
  have hr := (FP.id (A := Weighted)).snd.snd.length.neq (rightCount_fp.comp FP.id.fst)
  apply (((FP.const 0).nlt hp).and (((FP.const 0).nlt hq).and (hc.and (hl.and hr)))).congr
  intro t
  apply Bool.eq_iff_iff.mpr
  simp [data,Data.Valid,Nat.Coprime,leftCount,rightCount]


theorem splitQuasi_fp : FP (fun t : Header × List ℚ =>
    (splitQuasi t.1.1 t.1.2.1 t.1.2.2 t.2).map unpackData) := by
  have h : FP (fun t : Header × List ℚ => (t.1,t.2.take (leftCount t.1),
      t.2.drop (leftCount t.1))) :=
    FP.id.fst.pair (splitAt_fp.comp ((leftCount_fp.comp FP.id.fst).pair FP.id.snd))
  apply ((validWeight_fp.comp h).cond h.some (.const none)).congr
  intro t
  simp only [decide_eq_true_eq,splitQuasi,data,leftCount]
  split <;> rfl

def firstThree : List Word → Option ((Word × Word × Word) × List Word)
  | u::v::w::l => some ((u,v,w),l)
  | _ => none

theorem firstThree_fp : FP firstThree := by
  have tail : FP (fun t : Word × List Word =>
      (uncons t.2).map (fun y => ((t.1,y.1),y.2))) := by
    apply (FP.id.snd.uncons.option (.const none)
      ((FP.id.fst.fst.pair FP.id.snd.fst).pair FP.id.snd.snd).some).congr
    intro t
    cases uncons t.2 <;> rfl
  apply ((FP.id.uncons.bind tail).option (.const none)
    (FP.id.snd.snd.uncons.option (.const none)
      ((FP.id.fst.snd.fst.fst.pair (FP.id.fst.snd.fst.snd.pair FP.id.snd.fst)).pair
        FP.id.snd.snd).some)).congr
  rintro (_|⟨u,_|⟨v,_|⟨w,l⟩⟩⟩) <;> rfl


theorem readQuasi_fp : FP (fun w => (readQuasi w).map unpackData) := by
  have hh := (FP.readNat.comp (A := Word × Word × Word) FP.id.fst).zipOption
    ((FP.readNat.comp FP.id.snd.fst).zipOption (FP.readNat.comp FP.id.snd.snd))
  apply ((unpack_fp.bind firstThree_fp).bind
    (((hh.comp FP.id.fst).zipOption (FP.readRats.comp FP.id.snd)).bind splitQuasi_fp)).congr
  intro w
  unfold readQuasi
  cases unpack w with
  | none => rfl
  | some xs =>
    rcases xs with _|⟨u,_|⟨v,_|⟨k,ys⟩⟩⟩
    · rfl
    · rfl
    · rfl
    simp [firstThree]
    cases readNat u <;> cases readNat v <;> cases readNat k <;> cases readRats ys <;> rfl

end PlanarHgas.BitModel
