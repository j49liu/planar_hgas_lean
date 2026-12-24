import PlanarHgas.FPPack

/-! Recursion in blocks of two, compiled into a suffix fold. -/
namespace PlanarHgas.BitModel
open Polynomial
variable {A B : Type} [Width A] [Width B]

private abbrev State (A B : Type) := B × Option (A × B)

private def step (e : B) (f : A × A × B → B) (a : A) (s : State A B) : State A B :=
  (s.2.elim e (fun t => f (a,t)),some (a,s.1))

private theorem step_fp (e : B) {f : A × A × B → B} (hf : FP f) :
    FP (fun p : A × State A B => step e f p.1 p.2) :=
  (FP.id.snd.snd.option (.const e) (hf.comp (FP.id.fst.fst.pair FP.id.snd))).pair
    (FP.id.fst.pair FP.id.snd.fst).some

theorem FP.block {g : List A → B} {f : A × A × B → B} (hf : FP f) (e : B)
    (h1 : ∀ a, g [a] = e) (h2 : ∀ a b l, g (a::b::l) = f (a,b,g l))
    (p : ℕ[X]) (h : ∀ l, bits (g l) ≤ p.eval (bits l)) : FP g := by
  let init : State A B := (g [],none)
  have he (l : List A) : l.foldr (step e f) init =
      (g l,(BitModel.uncons l).map fun t => (t.1,g t.2)) := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons,ih]
      cases l <;> simp [step,BitModel.uncons,h1,h2]
  have main : FP (fun l : List A => l.foldr (step e f) init) := by
    apply FP.foldr (step_fp e hf) (p+(X+p+1))
    intro l
    have hl := h l
    rw [he,bits_pair,eval_add,eval_add,eval_add,eval_one,eval_X]
    apply Nat.add_le_add hl
    cases l with
    | nil => simp [BitModel.uncons]
    | cons a l =>
      have ht := (h l).trans (poly_mono p (bits_suffix (List.suffix_cons a l)))
      simp only [BitModel.uncons,Option.map_some,bits_some,bits_pair,bits_cons] at *
      omega
  exact main.fst.congr (fun l => congrArg Prod.fst (he l))

/-- Group consecutive entries. Reject odd length. -/
def pairs {A : Type} : List A → Option (List (A × A))
  | [] => some []
  | [_] => none
  | x::y::xs => (pairs xs).map ((x,y) :: ·)

theorem pairs_size (l : List A) : bits (pairs l) ≤ bits l + 1 := by
  induction l using pairs.induct with
  | case1 | case2 => simp [pairs]
  | case3 x y l ih =>
    rw [pairs]
    cases he : pairs l <;> simp [he] at *; omega

theorem pairs_fp : FP (pairs (A := A)) := by
  apply FP.block (f := fun t => t.2.2.map ((t.1,t.2.1) :: ·)) _ none
    (fun _ => rfl) (fun _ _ _ => rfl) (X+1) (fun l => by simpa using pairs_size l)
  refine (FP.id.snd.snd.option (.const none)
    (((FP.id.fst.fst.pair FP.id.fst.snd.fst).cons FP.id.snd).some)).congr ?_
  rintro ⟨x,y,l⟩
  cases l <;> rfl

end PlanarHgas.BitModel
