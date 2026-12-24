import PlanarHgas.StackGraph
import PlanarHgas.StackMachine
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! Compilation into a conventional finite control graph. A block has a
distinguished exit port. Linking a block redirects its exit without taking
a machine step. The two kinds of branches differ only in their exit links. -/
namespace PlanarHgas.Stack.Graph

structure Block where
  Label : Type
  [finite : Fintype Label]
  entry : Option Label
  depth : Label → ℕ
  op : Label → Op
  next : Label → Option Bool → Option Label

attribute [instance] Block.finite

namespace Block
variable {L : Type} {p : L → Instr L}

def Linked (a : Block) (p : L → Instr L) (i : Option a.Label → L) :=
  ∀ x, p (i (some x)) = .act (a.depth x) (a.op x) (fun b => i (a.next x b))

def empty : Block where
  Label := Empty
  entry := none
  depth := Empty.elim
  op := Empty.elim
  next := Empty.elim

def single (d : ℕ) (o : Op) : Block where
  Label := Unit
  entry := some ()
  depth _ := d
  op _ := o
  next _ _ := none

section Seq
variable (a b : Block)

def rightPort : Option b.Label → Option (a.Label ⊕ b.Label) := Option.map Sum.inr
def leftPort : Option a.Label → Option (a.Label ⊕ b.Label)
  | none => rightPort a b b.entry
  | some x => some (.inl x)

def seq : Block where
  Label := a.Label ⊕ b.Label
  entry := leftPort a b a.entry
  depth := Sum.elim a.depth b.depth
  op := Sum.elim a.op b.op
  next := Sum.elim (fun x k => leftPort a b (a.next x k)) (fun x k => rightPort a b (b.next x k))

variable {a b}

theorem Linked.left {i : Option (a.seq b).Label → L} (h : Linked (a.seq b) p i) :
    Linked a p (fun z => i (leftPort a b z)) := fun x => h (.inl x)

theorem Linked.right {i : Option (a.seq b).Label → L} (h : Linked (a.seq b) p i) :
    Linked b p (fun z => i (rightPort a b z)) := fun x => h (.inr x)
end Seq

section Select
variable (d : ℕ) (test : Option Bool → Bool) (loop : Bool) (a : Option Bool → Block)

abbrev Branch := Option (Σ b, (a b).Label)

def childPort (b : Option Bool) : Option (a b).Label → Option (Branch a)
  | none => if loop then some none else none
  | some x => some (some ⟨b,x⟩)

def select : Block where
  Label := Branch a
  entry := some none
  depth x := x.elim d (fun z => (a z.1).depth z.2)
  op x := x.elim .pop (fun z => (a z.1).op z.2)
  next x k := x.elim (if test k then childPort loop a k (a k).entry else none)
    (fun z => childPort loop a z.1 ((a z.1).next z.2 k))

variable {d test loop a}

theorem Linked.child {i : Option (select d test loop a).Label → L}
    (h : Linked (select d test loop a) p i) (b : Option Bool) :
    Linked (a b) p (fun z => i (childPort loop a b z)) := fun x => h (some ⟨b,x⟩)

theorem Linked.select {i : Option (select d test loop a).Label → L}
    (h : Linked (select d test loop a) p i) :
    p (i (some none)) = .act d .pop
      (fun k => i (if test k then childPort loop a k (a k).entry else none)) := h none

end Select

def code (a : Block) : Option a.Label → Instr (Option a.Label)
  | none => .halt
  | some x => .act (a.depth x) (a.op x) (a.next x)

theorem linked (a : Block) : Linked a a.code id := fun _ => rfl

end Block
end PlanarHgas.Stack.Graph

namespace PlanarHgas.Stack.Cmd
open Graph

def compile : {i j : ℕ} → Cmd i j → ℕ → Block
  | _,_, .skip, _ => .empty
  | _,_, .seq p q, d => (compile p d).seq (compile q d)
  | _,_, .under p, d => compile p (d+1)
  | _,_, .new, d => .single d .new
  | _,_, .free, d => .single d .free
  | _,_, .swap, d => .single d .swap
  | _,_, .push b, d => .single d (.push b)
  | _,_, .pop e f, d => .select d (fun _ => true) false
      (fun k => k.elim (compile e d) (fun b => compile (f b) d))
  | _,_, .loop t f, d => .select d (fun k => k.elim false t) true
      (fun k => k.elim .empty (fun b => compile (f b) d))

end PlanarHgas.Stack.Cmd
