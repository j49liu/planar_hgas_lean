import PlanarHgas.StackControl

/-! Finite control with a single word oracle. Ordinary commands never
compile to the reserved opcode `nop`. In this machine it submits the
selected stack to the oracle and pushes one reply bit on that stack.
Both the register cap and the polynomial clock apply independently of
the answers. Register positions are static constants of the graph. -/
namespace PlanarHgas.Stack.Ask
open Graph BitWords Polynomial

def action (o : Word → Bool) (op : Op) (xs : List Word) : Option Bool × List Word :=
  match op, xs with
  | .nop, x::ys => (none,(o x::x)::ys)
  | _, _ => Graph.action op xs

variable {L : Type}

def step (o : Word → Bool) (r : ℕ) (p : L → Instr L) (a : L × List Word) : L × List Word :=
  match p a.1 with
  | .halt => a
  | .act d op next =>
    let t := action o op (a.2.drop d)
    let ys := a.2.take d ++ t.2
    (next t.1,if ys.length ≤ r then ys else a.2)

structure Machine where
  Label : Type
  [finite : Finite Label]
  code : Label → Instr Label
  start : Label
  registers : ℕ
  clock : ℕ[X]

def Machine.state (m : Machine) (o : Word → Bool) (w : Word) (k : ℕ) :=
  (step o m.registers m.code)^[k] (m.start,[w])

def Machine.run (m : Machine) (o : Word → Bool) (w : Word) :=
  m.state o w (m.clock.eval w.length)

theorem Machine.bound (m : Machine) (o : Word → Bool) (w : Word) (k : ℕ) :
    (m.state o w k).2.length ≤ m.registers+1 := by
  unfold state
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (step o m.registers m.code)^[k] (m.start,[w]) = a at *
    rw [step]
    cases m.code a.1 with
    | halt => exact ih
    | act d op next =>
      dsimp only
      split
      · exact Nat.le_succ_of_le (by assumption)
      · exact ih

/-- A timeout is allowed to reject on other oracles. The specified
oracle must reach a halting state with the right output by the cutoff. -/
def Polytime (o : Word → Bool) (f : Word → Word) :=
  ∃ m : Machine, ∀ w, m.code (m.run o w).1 = .halt ∧ (m.run o w).2 = [f w]

variable {o : Word → Bool} {r : ℕ} {p : L → Instr L}
  {a b c : L × List Word} {n m : ℕ}

def Path (o : Word → Bool) (r : ℕ) (p : L → Instr L) (a b : L × List Word) (n : ℕ) :=
  (step o r p)^[n] a = b

namespace Path

theorem trans (h : Path o r p a b n) (g : Path o r p b c m) : Path o r p a c (n+m) := by
  unfold Path at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,g]

theorem first (h : Path o r p a b 1) (g : Path o r p b c n) : Path o r p a c (n+1) :=
  Nat.add_comm 1 n ▸ h.trans g

theorem final (h : Path o r p a b n) (hb : p b.1 = .halt) (hn : n ≤ m) : Path o r p a b m := by
  have hf : step o r p b = b := by rw [step,hb]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold Path at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,Function.iterate_fixed hf]

theorem act {d : ℕ} {op : Op} {next : Option Bool → L}
    {s : L} {pre x y : List Word} {k : Option Bool}
    (hp : p s = .act d op next) (hd : pre.length = d)
    (ho : action o op x = (k,y)) (hy : d+y.length ≤ r) :
    Path o r p (s,pre++x) (next k,pre++y) 1 := by
  subst d
  have hl : (pre++y).length ≤ r := by simpa using hy
  simp only [Path,Function.iterate_one,step,hp,List.drop_left,List.take_left,ho,if_pos hl]

theorem single {d : ℕ} {op : Op} {pre x y : List Word}
    {i : Option (Block.single d op).Label → L}
    (h : Block.Linked (Block.single d op) p i) (hd : pre.length = d)
    (ho : action o op x = (none,y)) (hy : d+y.length ≤ r) :
    Path o r p (i (Block.single d op).entry,pre++x) (i none,pre++y) 1 :=
  act (h ()) hd ho hy

variable {test : Option Bool → Bool} {loop : Bool} {f : Option Bool → Block}
  {d : ℕ} {i : Option (Block.select d test loop f).Label → L} {k : Option Bool}
  {pre x y : List Word}

theorem enter (h : Block.Linked (Block.select d test loop f) p i) (hd : pre.length = d)
    (ho : action o .pop x = (k,y)) (hy : d+y.length ≤ r) (ht : test k = true) :
    Path o r p (i (some none),pre++x) (i (Block.childPort loop f k (f k).entry),pre++y) 1 := by
  simpa only [ht,if_true] using act h.select hd ho hy

theorem exit (h : Block.Linked (Block.select d test loop f) p i) (hd : pre.length = d)
    (ho : action o .pop x = (k,y)) (hy : d+y.length ≤ r) (ht : test k = false) :
    Path o r p (i (some none),pre++x) (i none,pre++y) 1 := by
  simpa only [ht,Bool.false_eq_true,if_false] using act h.select hd ho hy

end Path

open Cmd

/-- The original command compiler still produces the same traces in
the extended instruction set, including when linked into a larger graph. -/
theorem pure_path {i j : ℕ} {c : Cmd i j} {x y : List Word} {t : ℕ} (h : c.Steps x y t) :
    ∀ (d : ℕ) (pre : List Word), pre.length = d → x.length = i → d+c.registers ≤ r →
      ∀ {link : Option (c.compile d).Label → L}, Block.Linked (c.compile d) p link →
      Path o r p (link (c.compile d).entry,pre++x) (link none,pre++y) t := by
  induction h <;> intro d pre hd hx hr link hb
  case skip => rfl
  case seq h _ ih ig =>
    rw [registers] at hr
    exact (ih d pre hd hx (by omega) hb.left).trans
      (ig d pre hd (h.length hx) (by omega) hb.right)
  case under w _ ih =>
    rw [registers] at hr
    have he := ih (d+1) (pre++[w]) (by simp [hd]) (by simpa using hx) (by omega) hb
    simpa only [List.append_assoc,List.singleton_append] using he
  case new =>
    rw [registers] at hr
    apply Path.single hb hd rfl
    simp only [List.length_cons]
    omega
  case free =>
    rw [registers] at hr
    apply Path.single hb hd rfl
    simp only [List.length_cons] at hx
    omega
  case swap =>
    rw [registers] at hr
    apply Path.single hb hd rfl
    simp only [List.length_cons] at hx ⊢
    omega
  case push =>
    rw [registers] at hr
    apply Path.single hb hd rfl
    simp only [List.length_cons] at hx ⊢
    omega
  case empty =>
    rename_i i j e f x y t h ih
    have hh : d + ([]::x).length ≤ r := by
      rw [hx]
      exact le_trans (Nat.add_le_add_left (registers_le _).1 _) hr
    rw [registers] at hr
    exact (Path.enter (o := o) hb (k := none) hd (x := []::x) (y := []::x) rfl hh rfl).first
      (ih d pre hd hx (by omega) (hb.child none))
  case bit =>
    rename_i i j e f b w x y t h ih
    have hh : d + ((b::w)::x).length ≤ r := by
      rw [hx]
      exact le_trans (Nat.add_le_add_left (registers_le _).1 _) hr
    rw [registers] at hr
    exact (Path.enter (o := o) hb (k := some b) hd (x := (b::w)::x) (y := w::x) rfl hh rfl).first
      (ih d pre hd hx (by cases b <;> omega) (hb.child (some b)))
  case done =>
    apply Path.exit hb (k := none) hd rfl _ rfl
    exact (Nat.add_le_add_left (hx.le.trans (registers_le _).1) _).trans hr
  case stop hc =>
    rename_i i c f b w x
    apply Path.exit hb (k := some b) hd rfl _ hc
    exact (Nat.add_le_add_left (hx.le.trans (registers_le _).1) _).trans hr
  case again =>
    rename_i i c f b w x y z t u hc h g' ih ig
    have hh : d + ((b::w)::x).length ≤ r := by
      rw [hx]
      exact le_trans (Nat.add_le_add_left (registers_le _).1 _) hr
    have ht := ig d pre hd (h.length hx) hr hb
    rw [registers] at hr
    exact (Path.enter (o := o) hb (k := some b) hd (x := (b::w)::x) (y := w::x) rfl hh hc).first
      ((ih d pre hd hx (by cases b <;> omega) (hb.child (some b))).trans ht)

end PlanarHgas.Stack.Ask
