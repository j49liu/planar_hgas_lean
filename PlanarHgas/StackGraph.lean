import PlanarHgas.Stack

/-! Deterministic control graphs for binary stacks. The register names
are positions in the active list. Inserting or removing an empty register
and exchanging two adjacent register names are finite-control operations
when the number of registers is bounded. -/
namespace PlanarHgas.Stack.Graph
open BitWords Polynomial

inductive Op
  | nop
  | new
  | free
  | swap
  | push (b : Bool)
  | pop

def action : Op → List Word → Option Bool × List Word
  | .new, xs => (none, [] :: xs)
  | .free, []::xs => (none, xs)
  | .swap, x::y::xs => (none, y::x::xs)
  | .push b, x::xs => (none, (b::x)::xs)
  | .pop, (b::x)::xs => (some b, x::xs)
  | _, xs => (none, xs)

def perform (d : ℕ) (op : Op) (xs : List Word) : Option Bool × List Word :=
  let r := action op (xs.drop d)
  (r.1,xs.take d ++ r.2)

inductive Instr (L : Type)
  | halt
  | act (depth : ℕ) (op : Op) (next : Option Bool → L)

def step {L : Type} (p : L → Instr L) (x : L × List Word) : L × List Word :=
  match p x.1 with
  | .halt => x
  | .act d op next =>
    let r := perform d op x.2
    (next r.1,r.2)

def Polytime (f : Word → Word) : Prop :=
  ∃ (L : Type) (_ : Finite L) (p : L → Instr L) (start : L) (r : ℕ) (q : ℕ[X]),
    ∀ w : Word, ∃ l, p l = .halt ∧ (step p)^[q.eval w.length] (start,[w]) = (l,[f w]) ∧
      ∀ k, ((step p)^[k] (start,[w])).2.length ≤ r

def Decides (P : Word → Prop) : Prop :=
  ∃ f : Word → Bool, Polytime (fun w => [f w]) ∧ ∀ w, f w = true ↔ P w

def ManyOne (P Q : Word → Prop) : Prop :=
  ∃ f : Word → Word, Polytime f ∧ ∀ w, P w ↔ Q (f w)

end PlanarHgas.Stack.Graph
