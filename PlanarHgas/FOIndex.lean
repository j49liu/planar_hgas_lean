import PlanarHgas.ConstantDepth

/-! Bounded first-order index formulas. A context specifies the free
numeric variables and the external input word. The grammar admits no
arbitrary functions of numeric variables. New variables are introduced
only by bounded quantification or by an ordered port of a single oracle.

The numeric vocabulary here is order, BIT, addition and multiplication.
Its relation to the vocabulary with just order and BIT is a separate
question from substitution and the circuit size bounds. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField

structure Context (A : Type) where
  input : A → Word
  vars : Set (A → ℕ)

variable {A B : Type} {Γ : Context A} {Δ : Context B} {O : Language}

def root : Context Word := ⟨id,{List.length}⟩

def Context.up (Γ : Context A) : Context (A × ℕ) :=
  ⟨fun a => Γ.input a.1, Set.range (fun f : Γ.vars => fun a : A × ℕ => f.val a.1) ∪ {Prod.snd}⟩

inductive Term (Γ : Context A) : (A → ℕ) → Prop
  | var {f} : f ∈ Γ.vars → Term Γ f
  | const (n : ℕ) : Term Γ (fun _ => n)
  | add {f g} : Term Γ f → Term Γ g → Term Γ (fun a => f a + g a)
  | mul {f g} : Term Γ f → Term Γ g → Term Γ (fun a => f a * g a)

inductive Form (O : Language) : {A : Type} → Context A → (A → Prop) → Prop
  | eq {A : Type} {Γ : Context A} {f g} :
      Term Γ f → Term Γ g → Form O Γ (fun a => f a = g a)
  | lt {A : Type} {Γ : Context A} {f g} :
      Term Γ f → Term Γ g → Form O Γ (fun a => f a < g a)
  | bit {A : Type} {Γ : Context A} {f g} :
      Term Γ f → Term Γ g → Form O Γ (fun a => (f a).testBit (g a) = true)
  | read {A : Type} {Γ : Context A} {f} :
      Term Γ f → Form O Γ (fun a => bitAt (Γ.input a) (f a) = true)
  | not {A : Type} {Γ : Context A} {p} :
      Form O Γ p → Form O Γ (fun a => ¬p a)
  | and {A : Type} {Γ : Context A} {p q} :
      Form O Γ p → Form O Γ q → Form O Γ (fun a => p a ∧ q a)
  | ex {A : Type} {Γ : Context A} {f} {p : A → ℕ → Prop} :
      Term Γ f → Form O Γ.up (fun ai => p ai.1 ai.2) →
      Form O Γ (fun a => ∃ i ≤ f a, p a i)
  | oracle {A : Type} {Γ : Context A} {w : A → Word} :
      Term Γ (fun a => (w a).length) →
      Form O Γ.up (fun ai => bitAt (w ai.1) ai.2 = true) → Form O Γ (fun a => O (w a))

variable {f g : A → ℕ} {p q : A → Prop}

theorem Term.pow (h : Term Γ f) (k : ℕ) : Term Γ (fun a => f a ^ k) := by
  induction k with
  | zero => simpa using (Term.const (Γ := Γ) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem Term.snd : Term Γ.up Prod.snd := .var (Or.inr rfl)

theorem Term.fst (h : Term Γ f) : Term Γ.up (fun a => f a.1) := by
  induction h with
  | var h => exact .var (Or.inl ⟨⟨_,h⟩,rfl⟩)
  | const n => exact .const n
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Form.congr (h : Form O Γ p) (he : ∀ a, p a ↔ q a) : Form O Γ q :=
  (show p = q from funext fun a => propext (he a)) ▸ h

theorem Form.const (O : Language) (Γ : Context A) (P : Prop) : Form O Γ (fun _ => P) := by
  by_cases h : P
  · exact (Form.eq (.const 0) (.const 0)).congr (by simp [h])
  · exact (Form.lt (.const 0) (.const 0)).congr (by simp [h])

theorem Form.le (hf : Term Γ f) (hg : Term Γ g) : Form O Γ (fun a => f a ≤ g a) :=
  (Form.lt hg hf).not.congr (by simp)

theorem Form.or (hp : Form O Γ p) (hq : Form O Γ q) : Form O Γ (fun a => p a ∨ q a) :=
  (hp.not.and hq.not).not.congr (fun _ => by tauto)

theorem Form.imp (hp : Form O Γ p) (hq : Form O Γ q) : Form O Γ (fun a => p a → q a) :=
  (hp.and hq.not).not.congr (fun _ => by tauto)

theorem Form.all {P : A → ℕ → Prop} (ht : Term Γ f)
    (h : Form O Γ.up (fun ai => P ai.1 ai.2)) : Form O Γ (fun a => ∀ i ≤ f a, P a i) :=
  (Form.ex (p := fun a i => ¬P a i) ht h.not).not.congr (by simp)

theorem Form.boolEx {P : A → Bool → Prop} (h : ∀ b, Form O Γ (fun a => P a b)) :
    Form O Γ (fun a => ∃ b, P a b) :=
  ((h false).or (h true)).congr (by simp)

theorem Form.fixedEx {P : A → ℕ → Prop} {d : ℕ}
    (h : ∀ i ≤ d, Form O Γ (fun a => P a i)) : Form O Γ (fun a => ∃ i ≤ d, P a i) := by
  induction d with
  | zero => simpa using h 0 le_rfl
  | succ d ih =>
    apply ((ih (fun i hi => h i (by omega))).or (h _ le_rfl)).congr
    intro a
    constructor
    · rintro (⟨i,hi,hp⟩|hp)
      · exact ⟨i,by omega,hp⟩
      · exact ⟨_,le_rfl,hp⟩
    · rintro ⟨i,hi,hp⟩
      rcases hi.eq_or_lt with rfl|hh
      · exact Or.inr hp
      · exact Or.inl ⟨i,Nat.le_of_lt_succ hh,hp⟩

structure Rename (Γ : Context A) (Δ : Context B) (r : B → A) : Prop where
  input : ∀ b, Γ.input (r b) = Δ.input b
  vars : ∀ f ∈ Γ.vars, Term Δ (fun b => f (r b))

variable {r : B → A}

theorem Rename.fst (Γ : Context A) : Rename Γ Γ.up Prod.fst :=
  ⟨fun _ => rfl,fun _ h => (Term.var h).fst⟩

theorem Rename.up (h : Rename Γ Δ r) :
    Rename Γ.up Δ.up (fun b => (r b.1,b.2)) := by
  refine ⟨fun b => h.input b.1,?_⟩
  rintro _ (⟨f,rfl⟩|he)
  · exact (h.vars f.val f.property).fst
  · rw [Set.mem_singleton_iff.mp he]
    exact .snd

theorem Rename.pair (h : Rename Γ Δ r) {k : B → ℕ} (hk : Term Δ k) :
    Rename Γ.up Δ (fun b => (r b,k b)) := by
  refine ⟨h.input,?_⟩
  rintro _ (⟨f,rfl⟩|he)
  · exact h.vars f.val f.property
  · rw [Set.mem_singleton_iff.mp he]
    exact hk

theorem Term.rename (h : Term Γ f) (hr : Rename Γ Δ r) : Term Δ (fun b => f (r b)) := by
  induction h with
  | var h => exact hr.vars _ h
  | const n => exact .const n
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Form.rename (h : Form O Γ p) (hr : Rename Γ Δ r) : Form O Δ (fun b => p (r b)) := by
  induction h generalizing B with
  | eq h k => exact .eq (h.rename hr) (k.rename hr)
  | lt h k => exact .lt (h.rename hr) (k.rename hr)
  | bit h k => exact .bit (h.rename hr) (k.rename hr)
  | read h => exact (Form.read (h.rename hr)).congr (fun b => by simp only [hr.input])
  | not _ ih => exact (ih hr).not
  | and _ _ ih ik => exact (ih hr).and (ik hr)
  | ex h _ ih => exact .ex (h.rename hr) (ih hr.up)
  | oracle h _ ih => exact .oracle (h.rename hr) (ih hr.up)

structure Source (O : Language) (Γ : Context A) (w : A → Word) : Prop where
  length : Term Γ (fun a => (w a).length)
  bits : Form O Γ.up (fun ai => bitAt (w ai.1) ai.2 = true)

variable {w : A → Word}

theorem Source.fst (h : Source O Γ w) : Source O Γ.up (fun a => w a.1) :=
  ⟨h.length.fst,h.bits.rename (Rename.fst Γ).up⟩

theorem Source.read (h : Source O Γ w) (hf : Term Γ f) :
    Form O Γ (fun a => bitAt (w a) (f a) = true) :=
  h.bits.rename ((show Rename Γ Γ id from ⟨fun _ => rfl,fun _ hx => .var hx⟩).pair hf)

end PlanarHgas.Circuits.FO
