import PlanarHgas.FPBlocks
import PlanarHgas.FPScalar
import PlanarHgas.BitSsr

/-! Decoding signed square-root sums. A dangling half of a pair
forces rejection. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial DenseRat

private theorem term_fp : FP (fun u : Word × Word => do
    let c ← readInt u.1
    let a ← readInt u.2
    return (c,a)) := by
  apply ((FP.readInt.comp FP.id.fst).zipOption (FP.readInt.comp FP.id.snd)).congr
  intro x
  cases readInt x.1 <;> cases readInt x.2 <;> rfl

theorem readSsrTerms_fp : FP readSsrTerms := by
  apply (pairs_fp.bind term_fp.mapM).congr
  intro xs
  induction xs using pairs.induct with
  | case1 | case2 => rfl
  | case3 a b xs ih =>
    rw [pairs,readSsrTerms,← ih]
    cases pairs xs with
    | none => simp
    | some ys =>
      simp only [Option.map_some,Option.bind_some,List.mapM_cons]
      cases readInt a <;> cases readInt b <;> rfl

theorem readSsr_fp : FP readSsr := by
  apply ((unpack_fp.bind FP.id.uncons).bind
    ((FP.readInt.comp FP.id.fst).zipOption (readSsrTerms_fp.comp FP.id.snd))).congr
  intro w
  unfold readSsr
  cases unpack w with
  | none => rfl
  | some xs =>
    cases xs with
    | nil => rfl
    | cons u ys =>
      simp [uncons]
      cases readSsrTerms ys <;> rfl


theorem sqrtSummand_fp : FP sqrtSummand := by
  have poly : FP (fun t : SsrTerm => [-t.2,0,1]) := FP.id.snd.ineg.cons (.const _)
  exact FP.id.fst.incl.pair
    (poly.pair ((FP.const 0).pair (FP.id.snd.iadd (.const 1)).incl))

theorem FP.all {A : Type} [Width A] {f : A → Bool} (hf : FP f) :
    FP (fun l : List A => l.all f) := by
  let step := fun a (b : Bool) => if f a then b else false
  have he (l : List A) : l.foldr step true = l.all f := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons,List.all_cons,ih]
      unfold step
      cases f a <;> rfl
  exact (FP.foldr (z := true) (f := step)
    ((hf.comp FP.id.fst).cond FP.id.snd (.const false)) 1
    (by intro l; rw [eval_one]; exact le_rfl)).congr he

theorem radicands_fp : FP positiveRadicands :=
  ((FP.const (0:ℤ)).ilt FP.id.snd).all

end PlanarHgas.BitModel
