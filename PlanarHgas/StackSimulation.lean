import PlanarHgas.StackWork

/-! Binary input and output are ordinary words, without a typed envelope.
A decision program halts with exactly one bit in its output register. -/
namespace PlanarHgas
open BitWords Polynomial

namespace Stack

def Polytime (f : Word → Word) : Prop :=
  ∃ (p : Cmd 1 1) (q : ℕ[X]), ∀ w, p.Runs [w] [f w] (q.eval w.length)

def Decides (P : Word → Prop) : Prop :=
  ∃ f : Word → Bool, Polytime (fun w => [f w]) ∧ ∀ w, f w = true ↔ P w

def ManyOne (P Q : Word → Prop) : Prop :=
  ∃ f : Word → Word, Polytime f ∧ ∀ w, P w ↔ Q (f w)

theorem Polytime.unique {f : Word → Word} (h : Polytime f) :
    ∃ (p : Cmd 1 1) (q : ℕ[X]), ∀ w,
      p.Runs [w] [f w] (q.eval w.length) ∧
      ∀ out t, p.Steps [w] out t → out = [f w] ∧ t ≤ q.eval w.length := by
  obtain ⟨p,q,h⟩ := h
  refine ⟨p,q,fun w => ⟨h w,?_⟩⟩
  intro out t ht
  obtain ⟨s,hs,hp⟩ := h w
  obtain ⟨rfl,rfl⟩ := ht.deterministic hp
  exact ⟨rfl,hs⟩

end Stack

namespace BitModel
open Stack Width

theorem FP.build {A B : Type} [Width A] [Width B] {f : A → B} (h : FP f) :
    Build bits code (fun a => code (f a)) := by
  obtain ⟨t,p,ht,hp⟩ := h
  exact ht.build.param ⟨p,fun a => (hp a).1⟩

theorem FP.machine {A B : Type} [Width A] [Width B] {f : A → B} (h : FP f) :
    ∃ (p : Cmd 1 1) (q : ℕ[X]), ∀ a, p.Runs [code a] [code (f a)] (q.eval (bits a)) :=
  h.build.program

theorem FP.raw {B : Type} [Width B] {f : Word → B} (h : FP f) :
    Build List.length (fun w : Word => w) (fun w => code (f w)) := by
  have hin := (Build.id (u := fun w : Word => w) .id).binary
  have hbit : Small (fun w : Word => w.length) bits := by
    exact ((Small.const 2).mul .id).mono (fun w => (bits_word w).le)
  exact (hin.congr (fun w => (code_binary w).symm)).trans (h.build.param hbit)

theorem FP.polytime {f : Word → Word} (h : FP f) : Polytime f :=
  (h.raw.congr (fun w => code_binary (f w))).unbinary.program

theorem RunsInP.machine {P : Word → Prop} (h : RunsInP P) : Decides P := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.raw.program,he⟩

theorem Reduces.machine {P Q : Word → Prop} (h : Reduces P Q) : ManyOne P Q := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.polytime,he⟩

end BitModel
end PlanarHgas
