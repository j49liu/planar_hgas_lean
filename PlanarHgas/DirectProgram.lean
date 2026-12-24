import PlanarHgas.DirectFacts

/-! A finite deterministic multitape procedure for a direct-connection
predicate. Four initial binary tapes carry length and addresses, with
as many initially blank work tapes as the procedure specifies. The
finite alphabet has symbols 0, 1, blank and any fixed number of extra
symbols. All heads read, write, and move by at most one cell per step.
A connection program can call this procedure on copies of its registers. -/

namespace PlanarHgas.Circuits.FO.Relative
open BitWords Serial

inductive Move
  | left | stay | right

abbrev Symbol (a : ℕ) := Fin (a+3)

structure Tape (a : ℕ) where
  left : List (Symbol a)
  right : List (Symbol a)

namespace Tape
variable {a : ℕ}

def load (w : Word) : Tape a :=
  ⟨[],w.map (fun b => if b then 1 else 0)⟩

def read (t : Tape a) : Symbol a := t.right.headD 2

def write (t : Tape a) (s : Symbol a) : Move → Tape a
  | .stay => ⟨t.left,s::t.right.tail⟩
  | .right => ⟨s::t.left,t.right.tail⟩
  | .left => ⟨t.left.tail,t.left.headD 2::s::t.right.tail⟩

end Tape

structure Procedure where
  states : ℕ
  symbols : ℕ
  work : ℕ
  start : Tag → Fin states
  step : Fin states → (Fin (work+4) → Symbol symbols) →
    Bool ⊕ (Fin states × (Fin (work+4) → Symbol symbols × Move))
  clock : ℕ

namespace Procedure

def loop (u : Procedure) : ℕ → Fin u.states → (Fin (u.work+4) → Tape u.symbols) → Bool
  | 0, _, _ => false
  | k+1, s, tapes =>
    match u.step s (fun i => (tapes i).read) with
    | .inl b => b
    | .inr (r,update) =>
      u.loop k r (fun i => (tapes i).write (update i).1 (update i).2)

def volume (a b c d : Word) := a.length+b.length+c.length+d.length+1

def run (u : Procedure) (t : Tag) (a b c d : Word) :=
  u.loop (u.clock * volume a b c d) (u.start t)
    (fun i => Tape.load ([a,b,c,d][i.val]?.getD []))

def checks (u : Procedure) (F : Facts) :=
  ∀ t a b c d, u.run t a b c d = true ↔
    F t (magnitude a) (magnitude b) (magnitude c) (magnitude d)

end Procedure

inductive Code
  | test (p : Program)
  | call (t : Tag) (a b c d : Register)
  | neg (p : Code)
  | and (p q : Code)

namespace Code

def accepts (F : Facts) (q : Request) : Code → Prop
  | .test p => p.accepts q
  | .call t a b c d => F t (a.value q) (b.value q) (c.value q) (d.value q)
  | .neg p => ¬p.accepts F q
  | .and p r => p.accepts F q ∧ r.accepts F q

def run (u : Procedure) (x : Tracks) : Code → Bool
  | .test p => p.run x
  | .call t a b c d => u.run t (a.tape x) (b.tape x) (c.tape x) (d.tape x)
  | .neg p => !(p.run u x)
  | .and p r => p.run u x && r.run u x

/-- A call pays for copying all input tracks and for its entire clock. -/
def visits (u : Procedure) (x : Tracks) : Code → ℕ
  | .test p => p.visits x
  | .call _ a b c d => (u.clock+1)*Procedure.volume (a.tape x) (b.tape x) (c.tape x) (d.tape x)
  | .neg p => p.visits u x + 1
  | .and p r => p.visits u x + r.visits u x + 1

theorem correct {u : Procedure} {F : Facts} (hu : u.checks F) (p : Code) (q : Request) :
    p.run u (encode q) = true ↔ p.accepts F q := by
  induction p with
  | test p => exact p.correct q
  | call => simp [run,accepts,hu _,Register.correct]
  | neg _ ih => simp [run,accepts,← ih]
  | and _ _ ih ik => simp [run,accepts,ih,ik]

theorem linear (p : Code) (u : Procedure) :
    ∃ k, ∀ (x : Tracks) (m : ℕ), FitsTracks x m → p.visits u x ≤ k*(m+1) := by
  induction p with
  | test p => exact p.linear
  | call t a b c d =>
    obtain ⟨i,hi⟩ := a.linear
    obtain ⟨j,hj⟩ := b.linear
    obtain ⟨k,hk⟩ := c.linear
    obtain ⟨l,hl⟩ := d.linear
    refine ⟨(u.clock+1)*(i+j+k+l+1),fun x m h => ?_⟩
    rw [visits,Nat.mul_assoc (u.clock+1)]
    apply Nat.mul_le_mul_left
    simp only [Procedure.volume,Nat.succ_mul,Nat.add_mul]
    have := hi x m h
    have := hj x m h
    have := hk x m h
    have := hl x m h
    omega
  | neg _ ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨i+1,fun x m h => ?_⟩
    have := hi x m h
    rw [visits,Nat.succ_mul]
    omega
  | and _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := ik
    refine ⟨i+j+1,fun x m h => ?_⟩
    have := hi x m h
    have := hj x m h
    rw [visits,Nat.succ_mul,Nat.add_mul]
    omega

def choose (p t e : Code) := neg (and (neg (and p t)) (neg (and (neg p) e)))

@[simp] theorem accepts_choose (F : Facts) (q : Request) (p t e : Code) :
    (choose p t e).accepts F q ↔ (p.accepts F q ∧ t.accepts F q) ∨
      (¬p.accepts F q ∧ e.accepts F q) := by simp [choose,accepts]; tauto

end Code
end PlanarHgas.Circuits.FO.Relative
