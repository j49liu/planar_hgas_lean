import PlanarHgas.SturmSigns

/-!
# Finite branching on polynomial signs

The subring R of functions on the parameter space specifies which
quantities may be tested. A piecewise constant output can take values
in any type, including propositions and natural numbers.
-/

namespace PlanarHgas.QE
open Sturm
noncomputable section

variable {A B C D : Type} {R : Subring (A → ℝ)}

/-- A finite decision tree. The three branches are selected by the
sign of a member of R. -/
inductive Piece (R : Subring (A → ℝ)) (P : (A → B) → Prop) : (A → B) → Prop
  | leaf {f} (h : P f) : Piece R P f
  | branch (p : R) {f g h} (hl : Piece R P f) (he : Piece R P g) (hr : Piece R P h) :
    Piece R P (fun a => if p.val a < 0 then f a else if 0 < p.val a then h a else g a)

/-- Finite sign tests determine the whole output. -/
def Disc (R : Subring (A → ℝ)) (f : A → B) :=
  Piece R (fun g => ∃ b, g = fun _ => b) f

variable {P : (A → B) → Prop} {Q : (A → C) → Prop} {f : A → B} {g : A → C}

theorem Piece.extend (hf : Piece R P f) (k : A → B → C)
    (hk : ∀ v, P v → Piece R Q (fun a => k a (v a))) :
    Piece R Q (fun a => k a (f a)) := by
  induction hf with
  | leaf h => exact hk _ h
  | branch p _ _ _ ihl ihe ihr =>
    convert Piece.branch p ihl ihe ihr using 1
    funext a
    by_cases h : p.val a < 0 <;> by_cases k : 0 < p.val a <;> simp [h,k]

theorem Piece.congr (hf : Piece R P f) {f' : A → B} (he : ∀ a, f a = f' a) :
    Piece R P f' := funext he ▸ hf

theorem Disc.const (R : Subring (A → ℝ)) (b : B) : Disc R (fun _ => b) :=
  .leaf ⟨b,rfl⟩

theorem Disc.bindPiece (hf : Disc R f) (k : B → A → C) (hk : ∀ b, Piece R Q (k b)) :
    Piece R Q (fun a => k (f a) a) := by
  apply Piece.extend hf (fun a b => k b a)
  rintro v ⟨b,rfl⟩
  exact hk b

theorem Disc.bind (hf : Disc R f) (k : B → A → C) (hk : ∀ b, Disc R (k b)) :
    Disc R (fun a => k (f a) a) := hf.bindPiece k hk

theorem Disc.map (hf : Disc R f) (k : B → C) : Disc R (fun a => k (f a)) :=
  hf.bind (fun b _ => k b) (fun _ => .const _ _)

theorem Disc.zip (hf : Disc R f) (hg : Disc R g) (k : B → C → D) :
    Disc R (fun a => k (f a) (g a)) :=
  hf.bind (fun b a => k b (g a)) (fun b => hg.map (k b))

theorem Disc.congr (hf : Disc R f) {f' : A → B} (he : ∀ a, f a = f' a) :
    Disc R f' := funext he ▸ hf

theorem Disc.ite {p : A → Prop} [DecidablePred p] {f g : A → B}
    (hp : Disc R p) (hf : Disc R f) (hg : Disc R g) :
    Disc R (fun a => if p a then f a else g a) := by
  classical
  refine (hp.bind (fun z a => if z then f a else g a) ?_).congr (by intro a; split <;> simp_all)
  intro z
  by_cases hz : z <;> simp [hz,hf,hg]

theorem Disc.sign (p : R) : Disc R (fun a => sgn (p.val a)) := by
  apply Disc.congr (f := fun a => if p.val a < 0 then (-1 : ℤ) else
    if 0 < p.val a then 1 else 0)
  · exact Piece.branch p (Disc.const _ _) (Disc.const _ _) (Disc.const _ _)
  intro a
  rcases lt_trichotomy (p.val a) 0 with h|h|h
  · simp [h,sgn_neg h]
  · simp [h]
  · simp [h,h.not_gt,sgn_pos h]

theorem negative_iff (x : ℝ) : x < 0 ↔ sgn x = -1 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [h,sgn_neg h]
  · simp [h]
  · simp [h.not_gt,sgn_pos h]

theorem positive_iff (x : ℝ) : 0 < x ↔ sgn x = 1 := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [h.not_gt,sgn_neg h]
  · simp [h]
  · simp [h,sgn_pos h]

theorem Disc.tests (hf : Disc R f) :
    ∃ s : Finset R, ∀ a b, (∀ p ∈ s, sgn (p.val a) = sgn (p.val b)) → f a = f b := by
  classical
  induction hf with
  | leaf h =>
    obtain ⟨v,rfl⟩ := h
    exact ⟨∅, fun _ _ _ => rfl⟩
  | branch p _ _ _ ihl ihe ihr =>
    obtain ⟨s,hs⟩ := ihl
    obtain ⟨t,ht⟩ := ihe
    obtain ⟨u,hu⟩ := ihr
    refine ⟨insert p (s ∪ t ∪ u),fun a b hab => ?_⟩
    have he := hab p (Finset.mem_insert_self ..)
    have hl := hs a b (fun q hq => hab q (by simp [hq]))
    have hm := ht a b (fun q hq => hab q (by simp [hq]))
    have hr := hu a b (fun q hq => hab q (by simp [hq]))
    simp only [negative_iff,positive_iff,he,hl,hm,hr]

end
end PlanarHgas.QE
