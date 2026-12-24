import PlanarHgas.FPIterate

/-! Field decoding at polynomial cost. Convert the dependent arrays to
lists and check the actual number of coefficients before returning them. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial

abbrev FieldLists := ℕ × List ℚ × List ℚ

def arrays (g : FieldData) : FieldLists :=
  (g.1,List.ofFn g.2.1,List.ofFn g.2.2)

def writeField (x : FieldLists) : Word :=
  pack (natWord x.1 :: ratBlocks (x.2.1 ++ x.2.2))

theorem writeField_fp : FP writeField :=
  pack_fp.comp ((FP.natWord.comp FP.id.fst).cons
    (FP.ratBlocks.comp (FP.id.snd.fst.append FP.id.snd.snd)))

@[simp] theorem write_arrays (g : FieldData) : writeField (arrays g) = fieldBits g := rfl

theorem split_arrays (n : ℕ) (xs : List ℚ) :
    (splitField n xs).map arrays =
      if 0 < n ∧ xs.length = 2*(n+1) then
        some (n,xs.take (n+1),xs.drop (n+1)) else none := by
  unfold splitField
  split
  · rename_i h
    rw [Option.map_some]
    unfold arrays
    simp only [Option.some.injEq,Prod.mk.injEq,true_and]
    constructor
    · apply List.ext_getElem
      · simp only [List.length_ofFn,List.length_take]; omega
      · intros
        rw [List.getElem_ofFn,List.getElem_take]
    · apply List.ext_getElem
      · simp only [List.length_ofFn,List.length_drop]; omega
      · intros
        rw [List.getElem_ofFn,List.getElem_drop]
  · rename_i h
    rfl


theorem FP.and {A : Type} [Width A] {f g : A → Bool} (hf : FP f) (hg : FP g) :
    FP (fun a => f a && g a) :=
  (hf.cond hg (.const false)).congr (by intro a; cases f a <;> rfl)

theorem split_arrays_fp :
    FP (fun t : ℕ × List ℚ => (splitField t.1 t.2).map arrays) := by
  have step : FP (fun t : ℕ × List ℚ => t.1+1) := FP.id.fst.nadd (.const 1)
  have test := ((FP.const 0).nlt (A := ℕ × List ℚ) FP.id.fst).and
    (FP.id.snd.length.neq ((FP.const 2).nmul step))
  apply (test.cond
    (FP.id.fst.pair ((FP.id.snd.take step).pair (FP.id.snd.drop step))).some
    (.const none)).congr
  intro t
  simp [split_arrays]

theorem readField_fp : FP (fun w => (readField w).map arrays) := by
  have blocks := (FP.readNat.comp (A := Word × List Word) FP.id.fst).zipOption
    (FP.readRats.comp FP.id.snd)
  apply ((unpack_fp.bind FP.id.uncons).bind (blocks.bind split_arrays_fp)).congr
  intro w
  unfold readField
  cases unpack w with
  | none => rfl
  | some xs =>
    cases xs with
    | nil => rfl
    | cons k ys =>
      simp [uncons]
      cases readNat k <;> cases readRats ys <;> rfl


theorem processField_fp {A : Type} [Width A] {f : FieldLists → A}
    (fallback : A) (hf : FP f) :
    FP (fun w => (readField w).elim fallback (fun g => f (arrays g))) := by
  apply (readField_fp.option (.const fallback) (hf.comp FP.id.snd)).congr
  intro w
  cases readField w <;> rfl

end PlanarHgas.BitModel
