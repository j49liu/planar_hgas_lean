import PlanarHgas.Slp

/-!
# Existential real certificates for straight-line computations

Each gate introduces one real variable and one equation of degree at
most two. Both signs have existential witnesses because the equations
determine every variable, including when the output is zero.
-/

namespace PlanarHgas.RealCertificate
open Slp
variable {n : ℕ}

/-- The only equations used are xᵢ = 1 and xᵢ = xⱼ op xₖ. The last
atom compares one variable to zero. All variables are existential. -/
inductive Atom (n : ℕ) where
  | one (i : Fin n)
  | gate (i : Fin n) (op : Op) (j k : Fin n)
  | sign (strict : Bool) (i : Fin n)
  deriving Repr

def Atom.weaken : Atom n → Atom (n+1)
  | .one i => .one i.castSucc
  | .gate i op j k => .gate i.castSucc op j.castSucc k.castSucc
  | .sign strict i => .sign strict i.castSucc

def Atom.holds (v : Fin n → ℝ) : Atom n → Prop
  | .one i => v i = 1
  | .gate i op j k => v i = match op with
    | .add => v j + v k
    | .sub => v j - v k
    | .mul => v j * v k
  | .sign strict i => if strict then 0 < v i else v i ≤ 0

theorem holds_weaken (v : Fin (n+1) → ℝ) (a : Atom n) :
    a.weaken.holds v ↔ a.holds (fun i => v i.castSucc) := by cases a <;> rfl

def equations : {n : ℕ} → Program n → List (Atom (n+1))
  | _, .one => [.one 0]
  | k+1, .step p op i j =>
    .gate (Fin.last (k+1)) op i.castSucc j.castSucc :: (equations p).map Atom.weaken

def sentence (strict : Bool) (p : Program n) : List (Atom (n+1)) :=
  .sign strict (Fin.last n) :: equations p

def satisfiable (s : List (Atom n)) : Prop := ∃ v : Fin n → ℝ, ∀ a ∈ s, a.holds v

theorem equations_length (p : Program n) : (equations p).length = n+1 := by
  induction p with
  | one => rfl
  | step _ _ _ _ ih => simp [equations,ih]

theorem sentence_length (strict : Bool) (p : Program n) :
    (sentence strict p).length = n+2 := by simp [sentence,equations_length]

theorem equations_iff (p : Program n) (v : Fin (n+1) → ℝ) :
    (∀ a ∈ equations p, a.holds v) ↔ ∀ i, v i = (p.val i : ℝ) := by
  induction p with
  | one => simp [equations,Atom.holds,Fin.forall_fin_one]
  | @step n p op i j ih =>
    simp only [equations,List.forall_mem_cons,List.forall_mem_map,holds_weaken,ih]
    constructor
    · rintro ⟨hg,h⟩ k
      induction k using Fin.lastCases with
      | cast k => rw [Program.val_old]; exact h k
      | last =>
        rw [Program.val_new]
        cases op <;> simp [Atom.holds,h,Op.apply] at hg ⊢ <;> exact hg
    · intro h
      have he (k : Fin (n+1)) : v k.castSucc = (p.val k : ℝ) := by
        rw [h,Program.val_old]
      refine ⟨?_,he⟩
      cases op <;> simp [Atom.holds,h,Op.apply]

theorem sentence_spec (strict : Bool) (p : Program n) :
    satisfiable (sentence strict p) ↔ if strict then p.positive else ¬ p.positive := by
  simp only [satisfiable,sentence,List.forall_mem_cons,equations_iff]
  constructor
  · rintro ⟨v,hv,he⟩
    cases strict <;> simpa [Atom.holds,he,Program.positive,Program.output] using hv
  · intro hp
    refine ⟨fun i => (p.val i : ℝ),?_,fun _ => rfl⟩
    cases strict <;> simpa [Atom.holds,Program.positive,Program.output] using hp

end PlanarHgas.RealCertificate
