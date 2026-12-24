import PlanarHgas.FOCircuit

/-! A second grammar restricts atoms to literal names and order, BIT,
and the external input predicate. The certificate on each existential
gives a polynomial witness bound. It is not part of the formula. In
particular it never restricts the witnesses that can make a formula true.
Any larger domain of quantification works equally well. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField

variable {A B : Type} {Γ : Context A} {Δ : Context B} {r : B → A} {O : Language}
inductive Name (Γ : Context A) : (A → ℕ) → Prop
  | var {f} : f ∈ Γ.vars → Name Γ f
  | const (n : ℕ) : Name Γ (fun _ => n)

section
variable {f g i : A → ℕ}
theorem Name.term (h : Name Γ f) : Term Γ f := by
  cases h with
  | var h => exact .var h
  | const n => exact .const n

theorem Name.fst (h : Name Γ f) : Name Γ.up (fun a => f a.1) := by
  cases h with
  | var h => exact .var (Or.inl ⟨⟨_,h⟩,rfl⟩)
  | const n => exact .const n

theorem Name.snd : Name Γ.up Prod.snd := .var (Or.inr rfl)

end
inductive Bare (O : Language) : {A : Type} → Context A → (A → Prop) → Prop
  | eq {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Bare O Γ (fun a => f a = g a)
  | lt {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Bare O Γ (fun a => f a < g a)
  | bit {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Bare O Γ (fun a => (f a).testBit (g a) = true)
  | read {A : Type} {Γ : Context A} {f} :
      Name Γ f → Bare O Γ (fun a => bitAt (Γ.input a) (f a) = true)
  | not {A : Type} {Γ : Context A} {p} :
      Bare O Γ p → Bare O Γ (fun a => ¬p a)
  | and {A : Type} {Γ : Context A} {p q} :
      Bare O Γ p → Bare O Γ q → Bare O Γ (fun a => p a ∧ q a)
  | ex {A : Type} {Γ : Context A} {f} {p : A → ℕ → Prop} :
      Term Γ f → (∀ a, (∃ j, p a j) → ∃ j ≤ f a, p a j) →
      Bare O Γ.up (fun ai => p ai.1 ai.2) → Bare O Γ (fun a => ∃ i, p a i)
  | oracle {A : Type} {Γ : Context A} {w : A → Word} :
      Name Γ (fun a => (w a).length) →
      Bare O Γ.up (fun ai => bitAt (w ai.1) ai.2 = true) → Bare O Γ (fun a => O (w a))

variable {f g i : A → ℕ} {p q : A → Prop}
theorem Bare.form (h : Bare O Γ p) : Form O Γ p := by
  induction h with
  | eq h g => exact .eq h.term g.term
  | lt h g => exact .lt h.term g.term
  | bit h g => exact .bit h.term g.term
  | read h => exact .read h.term
  | not _ ih => exact ih.not
  | and _ _ ih ik => exact ih.and ik
  | @ex _ _ f p hf hw _ ih =>
    exact (Form.ex (p := p) hf ih).congr
      (fun a => ⟨fun ⟨j,_,hj⟩ => ⟨j,hj⟩,hw a⟩)
  | oracle h _ ih => exact .oracle h.term ih

theorem Bare.congr (h : Bare O Γ p) (he : ∀ a, p a ↔ q a) : Bare O Γ q :=
  (show p = q from funext fun a => propext (he a)) ▸ h

theorem Bare.or (h : Bare O Γ p) (k : Bare O Γ q) : Bare O Γ (fun a => p a ∨ q a) :=
  (h.not.and k.not).not.congr (fun _ => by tauto)

theorem Bare.imp (h : Bare O Γ p) (k : Bare O Γ q) : Bare O Γ (fun a => p a → q a) :=
  (h.and k.not).not.congr (fun _ => by tauto)

theorem Bare.iff (h : Bare O Γ p) (k : Bare O Γ q) : Bare O Γ (fun a => p a ↔ q a) :=
  ((h.imp k).and (k.imp h)).congr (fun _ => iff_def.symm)

structure Ren (Γ : Context A) (Δ : Context B) (r : B → A) : Prop where
  input : ∀ b, Γ.input (r b) = Δ.input b
  vars : ∀ f ∈ Γ.vars, Name Δ (fun b => f (r b))

theorem Ren.fst (Γ : Context A) : Ren Γ Γ.up Prod.fst :=
  ⟨fun _ => rfl,fun _ h => (Name.var h).fst⟩

theorem Ren.up (h : Ren Γ Δ r) : Ren Γ.up Δ.up (fun b => (r b.1,b.2)) := by
  refine ⟨fun b => h.input b.1,?_⟩
  rintro _ (⟨f,rfl⟩|he)
  · exact (h.vars f.val f.property).fst
  · rw [Set.mem_singleton_iff.mp he]
    exact .snd

theorem Ren.pair (h : Ren Γ Δ r) {k : B → ℕ} (hk : Name Δ k) :
    Ren Γ.up Δ (fun b => (r b,k b)) := by
  refine ⟨h.input,?_⟩
  rintro _ (⟨f,rfl⟩|he)
  · exact h.vars f.val f.property
  · rw [Set.mem_singleton_iff.mp he]
    exact hk

theorem Name.ren (h : Name Γ f) (hr : Ren Γ Δ r) : Name Δ (fun b => f (r b)) := by
  cases h with
  | var h => exact hr.vars _ h
  | const n => exact .const n

theorem Bare.ren (h : Bare O Γ p) (hr : Ren Γ Δ r) : Bare O Δ (fun b => p (r b)) := by
  induction h generalizing B with
  | eq h k => exact .eq (h.ren hr) (k.ren hr)
  | lt h k => exact .lt (h.ren hr) (k.ren hr)
  | bit h k => exact .bit (h.ren hr) (k.ren hr)
  | read h => exact (Bare.read (h.ren hr)).congr (fun b => by simp only [hr.input])
  | not _ ih => exact (ih hr).not
  | and _ _ ih ik => exact (ih hr).and (ik hr)
  | @ex _ _ f p h k _ ih =>
    exact Bare.ex (p := fun b => p (r b)) (h.rename ⟨hr.input,fun _ h => (hr.vars _ h).term⟩)
      (fun b => k (r b)) (ih hr.up)
  | oracle h _ ih => exact .oracle (h.ren hr) (ih hr.up)

theorem Bare.fst (h : Bare O Γ p) : Bare O Γ.up (fun a => p a.1) := h.ren (Ren.fst Γ)

structure Value (O : Language) (Γ : Context A) (f : A → ℕ) : Prop where
  bound : ∃ b, Term Γ b ∧ ∀ a, f a ≤ b a
  graph : Bare O Γ.up (fun a => a.2 = f a.1)

theorem Value.name (h : Name Γ f) : Value O Γ f :=
  ⟨⟨f,h.term,fun _ => le_rfl⟩,.eq .snd h.fst⟩

theorem Value.const (n : ℕ) : Value O Γ (fun _ => n) := .name (.const n)

theorem Value.snd : Value O Γ.up Prod.snd := .name .snd

theorem Value.ren (h : Value O Γ f) (hr : Ren Γ Δ r) : Value O Δ (fun b => f (r b)) := by
  obtain ⟨b,hb,he⟩ := h.bound
  exact ⟨⟨_,hb.rename ⟨hr.input,fun _ h => (hr.vars _ h).term⟩,fun b => he (r b)⟩,
    h.graph.ren hr.up⟩

theorem Value.fst (h : Value O Γ f) : Value O Γ.up (fun a => f a.1) := h.ren (Ren.fst Γ)

theorem Value.bind {P : A → ℕ → Prop} (h : Value O Γ f)
    (k : Bare O Γ.up (fun a => P a.1 a.2)) : Bare O Γ (fun a => P a (f a)) := by
  obtain ⟨b,hb,he⟩ := h.bound
  apply (Bare.ex (p := fun a i => i = f a ∧ P a i) hb ?_ (h.graph.and k)).congr
  · simp
  · rintro a ⟨i,rfl',hi⟩
    exact ⟨i,rfl' ▸ he a,rfl',hi⟩

private theorem binary (h : Value O Γ f) (k : Value O Γ g) (R : ℕ → ℕ → Prop)
    (hr : Bare O Γ.up.up (fun a => R a.1.2 a.2)) : Bare O Γ (fun a => R (f a) (g a)) :=
  h.bind (P := fun a i => R i (g a)) (k.fst.bind (P := fun a j => R a.2 j) hr)

theorem Value.eq (h : Value O Γ f) (k : Value O Γ g) : Bare O Γ (fun a => f a = g a) :=
  binary h k (· = ·) (.eq Name.snd.fst .snd)

theorem Value.lt (h : Value O Γ f) (k : Value O Γ g) : Bare O Γ (fun a => f a < g a) :=
  binary h k (· < ·) (.lt Name.snd.fst .snd)

theorem Value.le (h : Value O Γ f) (k : Value O Γ g) : Bare O Γ (fun a => f a ≤ g a) :=
  (k.lt h).not.congr (by simp)

theorem Value.bit (h : Value O Γ f) (k : Value O Γ g) :
    Bare O Γ (fun a => (f a).testBit (g a) = true) :=
  binary h k (fun x y => x.testBit y = true) (.bit Name.snd.fst .snd)

theorem Value.ex {P : A → ℕ → Prop} (h : Value O Γ f)
    (k : Bare O Γ.up (fun a => P a.1 a.2)) : Bare O Γ (fun a => ∃ i ≤ f a, P a i) := by
  obtain ⟨b,hb,he⟩ := h.bound
  apply Bare.ex hb _ ((Value.snd.le h.fst).and k)
  rintro a ⟨j,hj,hj'⟩
  exact ⟨j,hj.trans (he a),hj,hj'⟩

theorem Value.all {P : A → ℕ → Prop} (h : Value O Γ f)
    (k : Bare O Γ.up (fun a => P a.1 a.2)) : Bare O Γ (fun a => ∀ i ≤ f a, P a i) :=
  (h.ex (P := fun a i => ¬P a i) k.not).not.congr (by simp)

end PlanarHgas.Circuits.FO
