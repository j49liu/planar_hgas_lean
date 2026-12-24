import PlanarHgas.FPInstructions

/-! Expansion of one rational gate into integer instructions. -/
namespace PlanarHgas.BitModel
namespace Compiler
open Slp

abbrev Addr := ℕ × ℕ
abbrev State := List RatGate × List Addr
abbrev Command := ((Bool × Bool) × ℕ) × Addr × Addr

def expand (x : Command) : List RatGate :=
  let op := x.1.1
  let k := x.1.2
  let a := x.2.1
  let b := x.2.2
  if op.1 then
    if op.2 then [(tag .mul,a.1,b.2),(tag .mul,a.2,b.1)]
    else [(tag .mul,a.1,b.1),(tag .mul,a.2,b.2)]
  else [(tag .mul,a.1,b.2),(tag .mul,a.2,b.1),(op,k+1,k+2),(tag .mul,a.2,b.2)]

def wires {n : ℕ} (a : Pair n) : Addr := (a.num,a.den)

theorem expand_spec {n : ℕ} (p : Program n) (a b : Pair n) (op : RatOp) :
    raw (op.emit p a b) = raw p ++ expand ((ratOp op,n),wires a,wires b) := by
  cases op <;> simp only [RatOp.emit,RatOp.cost,Program.combine,Program.times,raw_step,List.append_assoc,
    List.cons_append,List.nil_append] <;> rfl


theorem expand_fp : FP expand := by
  have ha : FP (fun x : Command => x.2.1) := FP.id.snd.fst
  have hb : FP (fun x : Command => x.2.2) := FP.id.snd.snd
  have k : FP (fun x : Command => x.1.2) := FP.id.fst.snd
  have h₁ := (FP.const (tag .mul)).pair (ha.fst.pair hb.snd)
  have h₂ := (FP.const (tag .mul)).pair (ha.snd.pair hb.fst)
  have h₃ := (FP.const (tag .mul)).pair (ha.fst.pair hb.fst)
  have h₄ := (FP.const (tag .mul)).pair (ha.snd.pair hb.snd)
  have h₅ := FP.id.fst.fst.pair ((k.nadd (.const 1)).pair (k.nadd (.const 2)))
  exact FP.id.fst.fst.fst.cond
    (FP.id.fst.fst.snd.cond (h₁.cons (h₂.cons (.const []))) (h₃.cons (h₄.cons (.const []))))
    (h₁.cons (h₂.cons (h₅.cons (h₄.cons (.const [])))))


def lookup (l : List Addr) (i : ℕ) : Addr :=
  l[if i < l.length then i else 0]?.getD (0,0)

theorem lookup_fp : FP (fun t : List Addr × ℕ => lookup t.1 t.2) := by
  apply (FP.id.fst.getElem? ((FP.id.snd.nlt FP.id.fst.length).cond FP.id.snd
    (.const 0))).getD (.const (0,0)) |>.congr
  simp [lookup]

def offset (k : ℕ) := (k-1,k)

def pass (s : State) (g : RatGate) : State :=
  let xs := s.1 ++ expand ((g.1,s.1.length),lookup s.2 g.2.1,lookup s.2 g.2.2)
  (xs,s.2 ++ [offset xs.length])

theorem pass_fp : FP (fun x : State × RatGate => pass x.1 x.2) := by
  have ha : FP (fun x : State × RatGate => lookup x.1.2 x.2.2.1) :=
    lookup_fp.comp (FP.id.fst.snd.pair FP.id.snd.snd.fst)
  have hb : FP (fun x : State × RatGate => lookup x.1.2 x.2.2.2) :=
    lookup_fp.comp (FP.id.fst.snd.pair FP.id.snd.snd.snd)
  have hx := FP.id.fst.fst.append (expand_fp.comp
    ((FP.id.snd.fst.pair FP.id.fst.fst.length).pair (ha.pair hb)))
  exact hx.pair (FP.id.fst.snd.snoc ((hx.length.nsub (.const 1)).pair hx.length))

end Compiler
end PlanarHgas.BitModel
