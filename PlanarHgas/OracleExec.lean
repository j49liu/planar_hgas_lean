import PlanarHgas.OracleStack

/-! Linking rules for oracle machines. Each routine has a static
register bound. Its trace may be used under any number of saved
registers and with any continuation plugged into its exit. -/
namespace PlanarHgas.Stack.Ask
open Graph BitWords Polynomial

structure Routine where
  block : ℕ → Block
  slots : ℕ

namespace Routine

def plain {i j : ℕ} (p : Cmd i j) : Routine := ⟨p.compile,p.registers⟩

def seq (f g : Routine) : Routine :=
  ⟨fun d => (f.block d).seq (g.block d),max f.slots g.slots⟩

def under (f : Routine) : Routine := ⟨fun d => f.block (d+1),f.slots+1⟩

def loop (f : Routine) : Routine :=
  ⟨fun d => .select d (fun b => b.getD false) true (fun _ => f.block d),max 1 f.slots⟩

def query : Routine := ⟨fun d => .single d .nop,1⟩

def machine (f : Routine) (q : ℕ[X]) : Machine :=
  ⟨Option (f.block 0).Label,(f.block 0).code,(f.block 0).entry,f.slots,q⟩

structure Runs (f : Routine) (o : Word → Bool) (xs ys : List Word) (t : ℕ) : Prop where
  apply : ∀ {L : Type} {p : L → Instr L} {r d : ℕ} {pre : List Word}, pre.length = d →
    d+f.slots ≤ r → ∀ {link : Option (f.block d).Label → L}, Block.Linked (f.block d) p link →
    ∃ s ≤ t, Path o r p (link (f.block d).entry,pre++xs) (link none,pre++ys) s

namespace Runs
variable {f g : Routine} {o : Word → Bool} {xs ys zs : List Word} {t u : ℕ}

theorem plain {i j : ℕ} {p : Cmd i j} (h : p.Runs xs ys t) (hx : xs.length = i) :
    (Routine.plain p).Runs o xs ys t := by
  constructor
  intro L g r d pre hd hr link hb
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,pure_path h d pre hd hx hr hb⟩

theorem mono (h : f.Runs o xs ys t) (ht : t ≤ u) : f.Runs o xs ys u := by
  constructor
  intro L p r d pre hd hr link hb
  obtain ⟨s,hs,h⟩ := h.apply hd hr hb
  exact ⟨s,hs.trans ht,h⟩

theorem seq (h : f.Runs o xs ys t) (k : g.Runs o ys zs u) :
    (f.seq g).Runs o xs zs (t+u) := by
  constructor
  intro L p r d pre hd hr link hb
  change d+max f.slots g.slots ≤ r at hr
  obtain ⟨s,hs,he⟩ := h.apply (r := r) hd (by omega) (Block.Linked.left (a := f.block d)
    (b := g.block d) hb)
  obtain ⟨z,hz,hg⟩ := k.apply (r := r) hd (by omega) (Block.Linked.right (a := f.block d)
    (b := g.block d) hb)
  exact ⟨_,Nat.add_le_add hs hz,he.trans hg⟩

theorem under (h : f.Runs o xs ys t) (w : Word) :
    f.under.Runs o (w::xs) (w::ys) t := by
  constructor
  intro L p r d pre hd hr link hb
  change d+(f.slots+1) ≤ r at hr
  have hh := h.apply (d := d+1) (pre := pre++[w]) (r := r) (by simp [hd]) (by omega) hb
  simpa only [List.append_assoc,List.singleton_append] using hh

theorem query (w : Word) : Routine.query.Runs o [w] [o w::w] 1 := by
  constructor
  intro L p r d pre hd hr link hb
  exact ⟨1,le_rfl,Path.single (op := .nop) hb hd rfl hr⟩

theorem stop (w : Word) : f.loop.Runs o [false::w] [w] 1 := by
  constructor
  intro L p r d pre hd hr link hb
  change d+max 1 f.slots ≤ r at hr
  have hn : d+[w].length ≤ r := by simp; omega
  exact ⟨1,le_rfl,Path.exit (test := fun b => b.getD false) (loop := true)
    (f := fun _ => f.block d) hb (k := some false) hd rfl hn rfl⟩

theorem again {w : Word} (h : f.Runs o [w] ys t) (k : f.loop.Runs o ys zs u) :
    f.loop.Runs o [true::w] zs (t+u+1) := by
  constructor
  intro L p r d pre hd hr link hb
  obtain ⟨b,hb',hp⟩ := k.apply hd hr hb
  change d+max 1 f.slots ≤ r at hr
  have hn : d+[w].length ≤ r := by simp; omega
  change Block.Linked (Block.select d (fun b => b.getD false) true (fun _ => f.block d)) p link at hb
  obtain ⟨a,ha,he⟩ := h.apply (r := r) hd (by omega) (hb.child (some true))
  have ht := Path.enter (o := o) hb (k := some true) hd (x := [true::w]) (y := [w]) rfl hn rfl
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add ha hb'),ht.first (he.trans hp)⟩

theorem machine {x y : Word} {q : ℕ[X]} (h : f.Runs o [x] [y] (q.eval x.length)) :
    (f.machine q).code ((f.machine q).run o x).1 = .halt ∧ ((f.machine q).run o x).2 = [y] := by
  obtain ⟨s,hs,he⟩ := h.apply (pre := []) rfl (show 0 + f.slots ≤ f.slots by simp) (f.block 0).linked
  have hv : (f.machine q).run o x = (none,[y]) := he.final rfl hs
  rw [hv]
  exact ⟨rfl,rfl⟩

end Runs
end Routine
end PlanarHgas.Stack.Ask
