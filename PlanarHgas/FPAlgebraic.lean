import PlanarHgas.FPNumbers
import PlanarHgas.BitAlgSum

/-! Bit-costed encoding and decoding of weighted algebraic sums. -/
namespace PlanarHgas.BitModel
open BitWords DenseRat

theorem summandBits_fp : FP summandBits := by
  have hr : FP (fun s : Summand => [s.1,s.2.2.1,s.2.2.2]) :=
    FP.id.fst.cons (FP.id.snd.snd.fst.cons (FP.id.snd.snd.snd.cons (.const [])))
  exact pack_fp.comp ((FP.ratBlocks.comp hr).append (FP.intBlocks.comp FP.id.snd.fst))

theorem algBits_fp : FP (fun a : ℚ × List Summand => algBits a.1 a.2) :=
  pack_fp.comp ((FP.intWord.comp FP.id.fst.num).cons
    ((FP.intWord.comp FP.id.fst.den.toInt).cons (summandBits_fp.map.comp FP.id.snd)))

private def readThen {A : Type} (g : List Word → Option A) : List Word → Option (ℚ × A)
  | u :: v :: xs => do
    let c ← readRat u v
    let a ← g xs
    return (c,a)
  | _ => none

private theorem readThen_fp {A : Type} [Width A] {g : List Word → Option A} (hg : FP g) :
    FP (readThen g) := by
  have hs : FP (fun t : (Word × List Word) × Word × List Word =>
      (readRat t.1.1 t.2.1).bind (fun c => (g t.2.2).map (fun a => (c,a)))) :=
    (FP.readRat.comp (FP.id.fst.fst.pair FP.id.snd.fst)).zipOption (hg.comp FP.id.snd.snd)
  apply (FP.id.uncons.bind (FP.id.snd.uncons.option (.const none) hs)).congr
  intro xs
  match xs with
  | [] | [_] => rfl
  | u :: v :: xs =>
    simp only [uncons,Option.bind_some,Option.elim_some,readThen]
    cases readRat u v <;> cases g xs <;> rfl

theorem readSummand_fp : FP readSummand := by
  have hreorder : FP (fun t : ℚ × ℚ × ℚ × List ℤ => (t.1,t.2.2.2,t.2.1,t.2.2.1)) :=
    FP.id.fst.pair (FP.id.snd.snd.snd.pair (FP.id.snd.fst.pair FP.id.snd.snd.fst))
  have ht := readThen_fp (readThen_fp (readThen_fp FP.readInts))
  apply (unpack_fp.bind (ht.mapOption hreorder)).congr
  intro w
  unfold readSummand
  cases unpack w with
  | none => rfl
  | some xs =>
    match xs with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp [readThen]
    | a::b::c::d::e::f::ys =>
      simp [readThen]
      cases readRat a b <;> cases readRat c d <;> cases readRat e f <;>
        cases readInts ys <;> rfl

theorem readAlg_fp : FP readAlg := by
  apply (unpack_fp.bind (readThen_fp readSummand_fp.mapM)).congr
  intro w
  unfold readAlg
  cases unpack w with
  | none => rfl
  | some xs =>
    match xs with
    | [] | [_] | _::_::_ => rfl

end PlanarHgas.BitModel
