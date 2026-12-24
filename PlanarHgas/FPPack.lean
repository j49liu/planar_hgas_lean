import PlanarHgas.BitRecursion

/-! Framing and unframing arbitrary binary blocks in the bit model.
The decoder keeps both interpretations of the current suffix, with
and without a pending data marker. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial

theorem blocks_width (xs : List Word) : bits xs = (pack xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [bits_cons,bits_word,ih,pack,List.length_append,length_frame]
    omega

theorem frame_fp : FP frame := by
  let step := fun (b : Bool) (w : Word) => true :: b :: w
  have h (w : Word) : w.foldr step [false] = frame w := by
    induction w with
    | nil => rfl
    | cons b w ih => rw [List.foldr_cons,ih]; rfl
  refine (FP.foldr (z := [false]) (f := step)
    ((FP.const true).cons (FP.id.fst.cons FP.id.snd)) (C 2*X+C 2) ?_).congr h
  intro w
  rw [h,bits_word,length_frame,eval_add,eval_mul,eval_C,eval_X,bits_word]
  omega

theorem pack_fp : FP pack := by
  let step := fun (w : Word) (l : Word) => frame w ++ l
  have h (xs : List Word) : xs.foldr step [] = pack xs := by
    induction xs with
    | nil => rfl
    | cons w xs ih => rw [List.foldr_cons,ih]; rfl
  refine (FP.foldr (z := []) (f := step)
    ((frame_fp.comp FP.id.fst).append FP.id.snd) (C 2 * X) ?_).congr h
  intro xs
  rw [h,bits_word,eval_mul,eval_C,eval_X,blocks_width]

private abbrev State := Option (List Word) × Option (List Word)

private def readStep (b : Bool) (s : State) : State :=
  (if b then s.2 else s.1.map ([] :: ·),
    (s.1.bind uncons).map (fun p => (b :: p.1) :: p.2))

private def start : State := (some [],none)

private theorem step_fp : FP (fun p : Bool × State => readStep p.1 p.2) := by
  have first : FP (fun p : Bool × State =>
      if p.1 then p.2.2 else p.2.1.map ([] :: ·)) :=
    FP.id.fst.cond FP.id.snd.snd
      (FP.id.snd.fst.mapOption ((FP.const []).cons FP.id))
  have view : FP (fun p : Bool × State => p.2.1.bind uncons) :=
    FP.id.snd.fst.bind FP.id.uncons
  have second : FP (fun p : Bool × State =>
      (p.2.1.bind uncons).map (fun q => (p.1 :: q.1) :: q.2)) := by
    refine (view.option (.const none)
      (((FP.id.fst.fst.cons FP.id.snd.fst).cons FP.id.snd.snd).some)).congr ?_
    intro p
    cases p.2.1.bind uncons <;> rfl
  exact first.pair second

private theorem readSteps (w : Word) :
    w.foldr readStep start = (unpack w,unpack (true::w)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.foldr_cons,ih]
    cases b <;> simp only [readStep,unpack,if_true,Bool.false_eq_true,if_false] <;>
      cases unpack w with
    | none => rfl
    | some xs => cases xs <;> rfl

private theorem unpack_width (w : Word) : bits (unpack w) ≤ w.length + 1 := by
  cases he : unpack w with
  | none => simp
  | some xs => rw [bits_some,blocks_width,pack_unpack he]

theorem unpack_fp : FP unpack := by
  have h : FP (fun w : Word => w.foldr readStep start) := by
    refine FP.foldr step_fp (X+C 3) ?_
    intro w
    rw [readSteps,bits_pair,eval_add,eval_X,eval_C,bits_word]
    have h₁ := unpack_width w
    have h₂ := unpack_width (true::w)
    rw [List.length_cons] at h₂
    omega
  exact h.fst.congr (fun w => congrArg Prod.fst (readSteps w))

end PlanarHgas.BitModel
