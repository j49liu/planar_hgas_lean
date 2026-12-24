import PlanarHgas.FPScalar
import PlanarHgas.FPBlocks

/-! Integer and rational coefficient blocks before outer framing. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial

theorem FP.intBlocks : FP BitWords.intBlocks := FP.intWord.map
theorem FP.readInts : FP BitWords.readInts := FP.readInt.mapM

private def ratCons (q : ℚ) (xs : List Word) :=
  intWord q.num :: intWord q.den :: xs

private theorem ratCons_fp : FP (fun t : ℚ × List Word => ratCons t.1 t.2) :=
  (FP.intWord.comp FP.id.fst.num).cons ((FP.intWord.comp FP.id.fst.den.toInt).cons FP.id.snd)

private theorem fold_ratCons (xs : List ℚ) : xs.foldr ratCons [] = ratBlocks xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih => rw [List.foldr_cons,ih]; rfl

theorem FP.ratBlocks : FP BitWords.ratBlocks := by
  refine (FP.foldr (z := []) (f := ratCons) ratCons_fp (C 2 * X) ?_).congr fold_ratCons
  intro xs
  simp only [eval_mul,eval_C,eval_X]
  induction xs with
  | nil => simp
  | cons q xs ih =>
    rw [List.foldr_cons,ratCons,bits_cons,bits_cons,bits_word,bits_word,
      length_intWord,length_intWord,Int.natAbs_natCast,bits_cons,bits_rat]
    omega

theorem FP.readRats : FP BitWords.readRats := by
  apply (pairs_fp.bind FP.readRat.mapM).congr
  intro xs
  induction xs using BitWords.readRats.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 u v xs ih =>
    rw [BitWords.readRats,pairs]
    cases hs : pairs xs with
    | none =>
      rw [hs] at ih
      rw [← ih]
      cases BitWords.readRat u v <;> rfl
    | some ys =>
      rw [hs] at ih
      rw [← ih]
      simp only [Option.map_some,Option.bind_some,List.mapM_cons]

end PlanarHgas.BitModel
