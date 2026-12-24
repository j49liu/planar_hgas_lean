import PlanarHgas.FPGenMatrix

/-! Two common special cases of the generator loop. -/

namespace PlanarHgas.BitModel.Builder
variable {A B D E : Type} [Width A] [Width B] [Width D] [Width E]
  [Frame A] [Frame B] [Frame D] [Frame E]

def scan (f : B → E → Gen E) (z : E) : List B → Gen E
  | [] => pure z
  | b::bs => do
    let u ← scan f z bs
    f b u

def descend (f : B → E → Gen (D × E)) (z : E) : List B → Gen (List D)
  | [] => pure []
  | b::bs => do
    let r ← f b z
    let ds ← descend f r.2 bs
    pure (r.1::ds)

private def scanStep (f : B → E → Gen E)
    (t : Unit × B × List Unit × E) : Gen (Unit × E) := do
  let u ← f t.2.1 t.2.2.2
  pure ((),u)

omit [Width B] [Width E] [Frame B] [Frame E] in
private theorem scan_eq (f : B → E → Gen E) (z : E) (xs : List B) :
    (do let u ← pass (scanStep f) () z xs; pure u.2 : Gen E) = scan f z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,← ih]
    rfl

theorem scan_build {f : A → B → E → Gen E} {z : A → E} {xs : A → List B}
    (hx : Safe xs) (hz : Safe z)
    (hf : Build (fun t : A × B × E => f t.1 t.2.1 t.2.2)) :
    Build (fun a => scan (f a) (z a) (xs a)) := by
  have hs : Build (fun t : A × B × List Unit × E => scanStep (f t.1) ((),t.2)) :=
    (hf.comp (Safe.id.fst.pair (Safe.id.snd.fst.pair Safe.id.snd.snd.snd))).map
      (Safe.unit.pair Safe.id.snd)
  have h := (pass_with (f := fun a => scanStep (f a)) hx hz hs).map Safe.id.snd.snd
  simp only [scan_eq] at h
  exact h

private def descendStep (f : B → E → Gen (D × E))
    (t : Unit × B × List D × E) := f t.2.1 t.2.2.2

omit [Width B] [Width D] [Width E] [Frame B] [Frame D] [Frame E] in
private theorem snoc (f : B → E → Gen (D × E)) (z : E) (xs : List B) (x : B) (s : Tape) :
    pass (descendStep f) () z (xs ++ [x]) s =
      let r := f x z s
      let u := pass (descendStep f) () r.1.2 xs r.2
      ((u.1.1 ++ [r.1.1],u.1.2),u.2) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    rw [List.cons_append,pass]
    simp only [StateT.bind,bind,StateT.pure,pure,ih]
    rfl

omit [Width B] [Width D] [Width E] [Frame B] [Frame D] [Frame E] in
private theorem descend_eq (f : B → E → Gen (D × E)) (z : E) (xs : List B) :
    (do let u ← pass (descendStep f) () z xs.reverse; pure u.1.reverse : Gen (List D)) =
      descend f z xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    funext s
    rw [List.reverse_cons,descend]
    simp only [← ih,StateT.bind,bind,StateT.pure,pure,snoc,List.reverse_append,
      List.reverse_singleton,List.cons_append,List.nil_append]
    rfl

theorem descend_build {f : A → B → E → Gen (D × E)} {z : A → E} {xs : A → List B}
    (hx : Safe xs) (hz : Safe z)
    (hf : Build (fun t : A × B × E => f t.1 t.2.1 t.2.2)) :
    Build (fun a => descend (f a) (z a) (xs a)) := by
  have hs : Build (fun t : A × B × List D × E => descendStep (f t.1) ((),t.2)) :=
    hf.comp (Safe.id.fst.pair (Safe.id.snd.fst.pair Safe.id.snd.snd.snd))
  have h := (pass_with (f := fun a => descendStep (f a)) hx.rev hz hs).map Safe.id.snd.fst.rev
  simp only [descend_eq] at h
  exact h

end PlanarHgas.BitModel.Builder
