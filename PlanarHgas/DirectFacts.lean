import PlanarHgas.FODlog

/-! Fixed formulas with an arbitrary direct-connection predicate.
The predicate describes the source circuit at a given input length.
Its value can depend on four numeric tracks and a finite tag, with no
first-order assumption on the predicate itself. -/

namespace PlanarHgas.Circuits.FO.Relative
open FixedField BitWords

inductive Tag
  | output | one | input | neg | all | any | maj | edge
  deriving DecidableEq

abbrev Facts := Tag → ℕ → ℕ → ℕ → ℕ → Prop

inductive Test (F : Facts) (O : Language) : {A : Type} → Context A → (A → Prop) → Prop
  | base {A : Type} {Γ : Context A} {P} : Bare O Γ P → Test F O Γ P
  | ask {A : Type} {Γ : Context A} {n i j k} (t : Tag) :
      Name Γ n → Name Γ i → Name Γ j → Name Γ k →
      Test F O Γ (fun a => F t (n a) (i a) (j a) (k a))
  | not {A : Type} {Γ : Context A} {p} :
      Test F O Γ p → Test F O Γ (fun a => ¬p a)
  | and {A : Type} {Γ : Context A} {p q} :
      Test F O Γ p → Test F O Γ q → Test F O Γ (fun a => p a ∧ q a)
  | witness {A : Type} {Γ : Context A} {f} {p : A → ℕ → Prop} :
      Term Γ f → (∀ a, (∃ j, p a j) → ∃ j ≤ f a, p a j) →
      Test F O Γ.up (fun ai => p ai.1 ai.2) → Test F O Γ (fun a => ∃ i, p a i)
  | oracle {A : Type} {Γ : Context A} {w : A → Word} :
      Name Γ (fun a => (w a).length) →
      Test F O Γ.up (fun ai => bitAt (w ai.1) ai.2 = true) → Test F O Γ (fun a => O (w a))

variable {A B : Type} {Γ : Context A} {Δ : Context B} {F : Facts} {O : Language}
  {r : B → A} {p q : A → Prop}

theorem Test.congr (h : Test F O Γ p) (e : ∀ a, p a ↔ q a) : Test F O Γ q :=
  (show p = q from funext fun a => propext (e a)) ▸ h

theorem Test.or (h : Test F O Γ p) (k : Test F O Γ q) : Test F O Γ (fun a => p a ∨ q a) :=
  (h.not.and k.not).not.congr (fun _ => by tauto)

theorem Test.ren (h : Test F O Γ p) (hr : Ren Γ Δ r) : Test F O Δ (fun b => p (r b)) := by
  induction h generalizing B with
  | base h => exact .base (h.ren hr)
  | ask t n i j k => exact .ask t (n.ren hr) (i.ren hr) (j.ren hr) (k.ren hr)
  | not _ ih => exact (ih hr).not
  | and _ ih h k => exact (h hr).and (k hr)
  | witness hf hw _ ih =>
    exact .witness (hf.rename ⟨hr.input,fun _ h => (hr.vars _ h).term⟩) (fun b => hw (r b)) (ih hr.up)
  | oracle h _ ih => exact .oracle (h.ren hr) (ih hr.up)

theorem Test.ex {f : A → ℕ} {P : A → ℕ → Prop} (hf : Term Γ f)
    (h : Test F O Γ.up (fun ai => P ai.1 ai.2)) : Test F O Γ (fun a => ∃ i ≤ f a, P a i) :=
  .witness hf (fun _ ⟨i,hi,ht⟩ => ⟨i,hi,hi,ht⟩)
    ((Test.base (Value.snd.le hf.fst.value)).and h)

theorem Test.fst (h : Test F O Γ p) : Test F O Γ.up (fun a => p a.1) :=
  h.ren (Ren.fst Γ)

/-- Interpret the input of a bare formula by an arbitrary family of
Boolean subcircuits. Every input occurrence is replaced, including
occurrences below nested oracle gates. -/
private theorem substitute (h : Bare O Γ p)
    (hr : ∀ f ∈ Γ.vars, Name Δ (fun b => f (r b)))
    (hb : Test F O Δ.up (fun bi => bitAt (Γ.input (r bi.1)) bi.2 = true)) :
    Test F O Δ (fun b => p (r b)) := by
  have name {U V : Type} {G : Context U} {H : Context V} {s : V → U}
      (h : ∀ f ∈ G.vars, Name H (fun b => f (s b))) {f} (hf : Name G f) :
      Name H (fun b => f (s b)) := by
    cases hf with
    | var hf => exact h _ hf
    | const _ => exact .const _
  have up {U V : Type} {G : Context U} {H : Context V} {s : V → U}
      (h : ∀ f ∈ G.vars, Name H (fun b => f (s b))) :
      ∀ f ∈ G.up.vars, Name H.up (fun b => f (s b.1,b.2)) := by
    rintro _ (⟨f,rfl⟩|e)
    · exact (h _ f.property).fst
    · rw [Set.mem_singleton_iff.mp e]
      exact .snd
  have next {U V : Type} {G : Context U} {H : Context V} {s : V → U}
      (h : Test F O H.up (fun bi => bitAt (G.input (s bi.1)) bi.2 = true)) :
      Test F O H.up.up (fun bi => bitAt (G.input (s bi.1.1)) bi.2 = true) :=
    h.ren (Ren.fst H).up
  have term {U V : Type} {G : Context U} {H : Context V} {s : V → U}
      (h : ∀ f ∈ G.vars, Name H (fun b => f (s b))) {f} (hf : Term G f) :
      Term H (fun b => f (s b)) := by
    induction hf with
    | var hf => exact (h _ hf).term
    | const _ => exact .const _
    | add _ _ ih ik => exact ih.add ik
    | mul _ _ ih ik => exact ih.mul ik
  induction h generalizing B with
  | eq h k => exact .base (.eq (name hr h) (name hr k))
  | lt h k => exact .base (.lt (name hr h) (name hr k))
  | bit h k => exact .base (.bit (name hr h) (name hr k))
  | read h =>
    have hi : Ren Δ Δ id := ⟨fun _ => rfl, fun _ h => .var h⟩
    exact hb.ren (hi.pair (name hr h))
  | not _ ih => exact (ih hr hb).not
  | and _ _ ih ik => exact (ih hr hb).and (ik hr hb)
  | @ex _ _ f p hf hw _ ih =>
    apply (Test.ex (P := fun b => p (r b)) (term hr hf) (ih (up hr) (next hb))).congr
    exact fun b => ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,hw (r b)⟩
  | oracle h _ ih => exact .oracle (name hr h) (ih (up hr) (next hb))

theorem Test.majority {w : A → Word} (hs : Implements O)
    (hl : Term Γ (fun a => (w a).length))
    (hb : Test F O Γ.up (fun ai => bitAt (w ai.1) ai.2 = true)) :
    Test F O Γ (fun a => FixedField.majority (w a)) := by
  let Δ : Context A := ⟨w,Γ.vars⟩
  have ht : Term Δ (fun a => (w a).length) := by
    have transfer {f} (h : Term Γ f) : Term Δ f := by
      induction h with
      | var h => exact .var h
      | const n => exact .const n
      | add _ _ h k => exact h.add k
      | mul _ _ h k => exact h.mul k
    exact transfer hl
  exact substitute (r := id) (Form.bare (hs (Γ := Δ) (w := w) ⟨ht,.read .snd⟩))
    (fun _ h => .var h) hb

end PlanarHgas.Circuits.FO.Relative
