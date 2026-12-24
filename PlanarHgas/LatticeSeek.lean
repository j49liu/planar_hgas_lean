import PlanarHgas.LatticeSwap

/-! The search for an adjacent pair with a factor-two drop in the
squared lengths of the orthogonalized vectors. -/
namespace PlanarHgas.Lattice

variable {m : ℕ}

def dropTest (p : List (Vec m)) (x y : Vec m) : Bool :=
  decide (2 * sqLen (proj (residual p x) (residual p y)) < sqLen (residual p x))

def Reduced (xs : List (Vec m)) : Prop :=
  ∀ p x y t, xs = p ++ x :: y :: t → dropTest p x y = false

def lattice (xs : List (Vec m)) := Submodule.span ℤ {z | z ∈ xs}

def seek (p : List (Vec m)) :
    List (Vec m) → Option (List (Vec m) × Vec m × Vec m × List (Vec m))
  | x :: y :: t =>
    if dropTest p x y then some (p,x,y,t) else seek (p ++ [x]) (y::t)
  | _ => none

theorem seek_spec {p xs q : List (Vec m)} {x y : Vec m} {t : List (Vec m)}
    (he : seek p xs = some (q,x,y,t)) :
    p ++ xs = q ++ x :: y :: t ∧ dropTest q x y = true := by
  induction xs generalizing p with
  | nil => simp [seek] at he
  | cons a xs ih =>
    cases xs with
    | nil => simp [seek] at he
    | cons b xs =>
      rw [seek] at he
      split at he
      · cases he
        exact ⟨rfl,by assumption⟩
      · simpa using ih he

theorem seek_bad {p q : List (Vec m)} {x y : Vec m} {t : List (Vec m)}
    (he : seek p (q ++ x :: y :: t) = none) : dropTest (p ++ q) x y = false := by
  induction q generalizing p with
  | nil => cases hd : dropTest p x y <;> simp_all [seek]
  | cons a q ih =>
    have he' : seek (p ++ [a]) (q ++ x :: y :: t) = none := by
      rw [List.cons_append] at he
      cases h : q ++ x :: y :: t with
      | nil => simp at h
      | cons b bs =>
        rw [h,seek] at he
        split at he
        · contradiction
        · exact he
    simpa using ih he'

theorem seek_none {xs : List (Vec m)} (he : seek [] xs = none) : Reduced xs := by
  rintro p x y t rfl
  simpa using seek_bad (q := p) he

end PlanarHgas.Lattice
