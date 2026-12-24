import PlanarHgas.FPAlgebraic

/-! A rational comparison constant followed by one block per input item. -/

namespace PlanarHgas.ComparisonBits
open BitWords BitModel
open private readThen readThen_fp from PlanarHgas.FPAlgebraic

variable {A : Type}

def encode (e : A → Word) (b : ℚ) (xs : List A) : Word :=
  pack (intWord b.num :: intWord b.den :: xs.map e)

def read (d : Word → Option A) (w : Word) : Option (ℚ × List A) := do
  let u :: v :: xs ← unpack w | none
  let b ← readRat u v
  let ys ← xs.mapM d
  return (b,ys)

theorem read_encode {e : A → Word} {d : Word → Option A}
    (h : ∀ a, d (e a) = some a) (b : ℚ) (xs : List A) :
    read d (encode e b xs) = some (b,xs) := by
  have he : (xs.map e).mapM d = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.mapM_cons,h,ih]; rfl
  simp [encode,read,unpack_pack,readRat_words,he,-List.mapM_map]

theorem encode_fp [Width A] {e : A → Word} (he : FP e) :
    FP (fun t : ℚ × List A => encode e t.1 t.2) :=
  pack_fp.comp ((FP.intWord.comp FP.id.fst.num).cons
    ((FP.intWord.comp FP.id.fst.den.toInt).cons (he.map.comp FP.id.snd)))

theorem read_fp [Width A] {d : Word → Option A} (hd : FP d) : FP (read d) := by
  apply (unpack_fp.bind (readThen_fp hd.mapM)).congr
  intro w
  unfold read
  cases unpack w with
  | none => rfl
  | some xs => match xs with
    | [] | [_] | _::_::_ => rfl

end PlanarHgas.ComparisonBits
