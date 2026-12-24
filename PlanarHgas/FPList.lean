import PlanarHgas.FPPair

/-! List combinators with a polynomial bound on every intermediate list. -/
namespace PlanarHgas.BitModel
open Polynomial List

variable {A B D : Type} [Width A] [Width B] [Width D]

@[simp] theorem bits_reverse (xs : List A) : bits xs.reverse = bits xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]; omega

theorem reverse_fp : FP (@List.reverse A) := by
  let step := fun (a : A) ys => ys ++ [a]
  have he (xs : List A) : xs.foldr step [] = xs.reverse := by
    induction xs <;> simp_all [step]
  exact (FP.foldr (z := []) (f := step)
    (FP.id.snd.append (FP.id.fst.cons (.const []))) X
    (fun xs => by simp [he])).congr he

theorem FP.reverse {u : A → List B} (hu : FP u) : FP (fun x => (u x).reverse) :=
  reverse_fp.comp hu

theorem FP.foldl {z : D} {f : D → A → D} (hf : FP (fun p : D × A => f p.1 p.2))
    (p : ℕ[X]) (h : ∀ xs : List A, bits (xs.foldl f z) ≤ p.eval (bits xs)) :
    FP (fun xs : List A => xs.foldl f z) := by
  have he (xs : List A) : xs.foldr (fun a d => f d a) z = xs.reverse.foldl f z := by
    induction xs <;> simp_all
  have hh : FP (fun xs : List A => xs.foldr (fun a d => f d a) z) :=
    FP.foldr (hf.comp (FP.id.snd.pair FP.id.fst)) p
      (fun xs => by rw [he]; simpa using h xs.reverse)
  exact (hh.comp reverse_fp).congr (by simp [he])


theorem FP.flatMap {f : A → List B} (hf : FP f) :
    FP (fun xs : List A => xs.flatMap f) := by
  obtain ⟨p,hp⟩ := hf.output
  let step := fun a ys => f a ++ ys
  have he (xs : List A) : xs.foldr step [] = xs.flatMap f := by
    induction xs <;> simp_all [step]
  refine (FP.foldr (z := []) (f := step)
    ((hf.comp FP.id.fst).append FP.id.snd) (X*p) ?_).congr he
  intro xs
  rw [he,eval_mul,eval_X]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [flatMap_cons,bits_append,bits_cons]
    apply (Nat.add_le_add (hp a) ih).trans
    have ha := poly_mono p (show bits a ≤ bits a + bits xs + 1 by omega)
    have hs := Nat.mul_le_mul_left (bits xs)
      (poly_mono p (show bits xs ≤ bits a + bits xs + 1 by omega))
    nlinarith

theorem FP.filter {f : A → Bool} (hf : FP f) :
    FP (fun xs : List A => xs.filter f) := by
  apply (hf.cond (FP.id.cons (.const [])) (.const [])).flatMap.congr
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [flatMap_cons,filter_cons,ih]
    cases f a <;> simp


theorem FP.attachInput {v : A → List B} (hv : FP v) :
    FP (fun a => (v a).map fun b => (a,b)) := by
  obtain ⟨p,hp⟩ := hv.output
  let step := fun u : A × B × List (A × B) => (u.1,u.2.1) :: u.2.2
  have he (a : A) (xs : List B) : fold step a [] xs = xs.map fun b => (a,b) := by
    unfold fold step
    induction xs <;> simp_all
  have hstep : FP step := (FP.id.fst.pair FP.id.snd.fst).cons FP.id.snd.snd
  refine (hv.reduce (.const []) hstep (p*(X+p+1)) ?_).congr (fun a => he a _)
  intro a s hs
  rw [he,eval_mul,eval_add,eval_add,eval_X,eval_one]
  have h := (bits_suffix hs).trans (hp a)
  exact (bits_map_le s (k := bits a + p.eval (bits a))
    (fun b hb => by rw [bits_pair]; exact Nat.add_le_add_left ((bits_mem hb).trans h) _)).trans
    (Nat.mul_le_mul_right _ ((length_le s).trans h))

theorem FP.mapWith {v : A → List B} {f : A × B → D} (hv : FP v) (hf : FP f) :
    FP (fun a => (v a).map fun b => f (a,b)) :=
  (hf.map.comp hv.attachInput).congr (by simp [Function.comp_def])

theorem FP.getElem? {v : A → List B} {n : A → ℕ} (hv : FP v) (hn : FP n) :
    FP (fun a => (v a)[n a]?) := by
  apply ((hv.drop hn).uncons.mapOption FP.id.fst).congr
  intro a
  rw [← List.head?_drop]
  cases (v a).drop (n a) <;> rfl

end PlanarHgas.BitModel
