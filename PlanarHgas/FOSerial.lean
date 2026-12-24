import PlanarHgas.FOScan

/-! A fixed bit-serial program for direct connection. The query uses
separate binary tracks for the length, each port, and the gate parameter.
The gate kind and the presence of a track are finite tags. Each program
mentions just finitely many tracks. All data-dependent operations are
scans, copies, or finite Boolean operations. -/

namespace PlanarHgas.Circuits.FO.Serial

open BitWords FixedField

inductive Kind
  | fixed | input | neg | all | any | oracle
  deriving DecidableEq

structure Request where
  n : ℕ
  path : List ℕ
  kind : Kind
  arg : ℕ

structure Tracks where
  len : Word
  path : List Word
  kind : Kind
  arg : Word

def encode (q : Request) : Tracks :=
  ⟨natWord q.n,q.path.map natWord,q.kind,natWord q.arg⟩

def powerTrack (xs : Word) : ℕ → Word
  | 0 => [true]
  | k+1 => xs.map (fun _ => false) ++ powerTrack xs k

private theorem prefix_zero (xs ys : Word) :
    magnitude (xs.map (fun _ => false) ++ ys) = 2^xs.length * magnitude ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change Nat.bit false (magnitude (xs.map (fun _ => false) ++ ys)) = _
    rw [ih,Nat.bit_val,List.length_cons,pow_succ']
    simp [mul_assoc]

theorem magnitude_powerTrack (xs : Word) (k : ℕ) :
    magnitude (powerTrack xs k) = (2^xs.length)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powerTrack,prefix_zero,ih,pow_succ']

theorem length_powerTrack (xs : Word) (k : ℕ) :
    (powerTrack xs k).length = xs.length*k+1 := by
  induction k with
  | zero => simp [powerTrack]
  | succ k ih => simp [powerTrack,ih,Nat.mul_succ]; omega

inductive Register
  | length
  | port (j : ℕ)
  | parameter
  | constant (c : ℕ)
  | capacity (k : ℕ)

def Register.value (q : Request) : Register → ℕ
  | .length => q.n
  | .port j => q.path[j]?.getD 0
  | .parameter => q.arg
  | .constant c => c
  | .capacity k => (2^(q.n.size+1))^k

def Register.tape (x : Tracks) : Register → Word
  | .length => x.len
  | .port j => x.path[j]?.getD []
  | .parameter => x.arg
  | .constant c => natWord c
  | .capacity k => powerTrack x.len k

theorem Register.correct (r : Register) (q : Request) :
    magnitude (r.tape (encode q)) = r.value q := by
  cases r with
  | port i =>
    simp only [tape,encode,value,List.getElem?_map]
    cases q.path[i]? <;> simp [magnitude_natWord]
    rfl
  | _ => simp [tape,encode,value,magnitude_natWord,magnitude_powerTrack,length_natWord]

def FitsTracks (x : Tracks) (m : ℕ) : Prop :=
  x.len.length ≤ m ∧ x.arg.length ≤ m ∧ ∀ w ∈ x.path, w.length ≤ m

theorem Register.linear (r : Register) :
    ∃ k, ∀ (x : Tracks) (m : ℕ), FitsTracks x m → (r.tape x).length ≤ k*(m+1) := by
  cases r with
  | length => exact ⟨1,fun _ _ h => by simp [tape]; exact h.1.trans (Nat.le_succ _)⟩
  | parameter => exact ⟨1,fun _ _ h => by simp [tape]; exact h.2.1.trans (Nat.le_succ _)⟩
  | port i =>
    refine ⟨1,fun x m h => ?_⟩
    simp only [tape,one_mul]
    cases he : x.path[i]? with
    | none => simp
    | some w => exact (h.2.2 _ (List.mem_of_getElem? he)).trans (Nat.le_succ _)
  | constant c =>
    exact ⟨(natWord c).length,fun _ _ _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  | capacity k =>
    refine ⟨k+1,fun x m h => ?_⟩
    rw [tape,length_powerTrack,Nat.succ_mul,Nat.mul_succ,Nat.mul_comm k m]
    have := Nat.mul_le_mul_right k h.1
    omega

inductive Program
  | atEnd (j : ℕ)
  | tag (t : Kind)
  | lt (x y : Register)
  | bit (x y : Register)
  | neg (p : Program)
  | and (p r : Program)

namespace Program

def accepts (q : Request) : Program → Prop
  | .atEnd j => q.path.length ≤ j
  | .tag t => q.kind = t
  | .lt x y => x.value q < y.value q
  | .bit x y => (x.value q).testBit (y.value q) = true
  | .neg p => ¬ p.accepts q
  | .and p r => p.accepts q ∧ r.accepts q

def run (x : Tracks) : Program → Bool
  | .atEnd j => x.path[j]?.isNone
  | .tag t => decide (x.kind = t)
  | .lt a b => (borrow false (a.tape x) (b.tape x)).1
  | .bit a b => (lookup (a.tape x) (b.tape x)).1
  | .neg p => !(p.run x)
  | .and p r => p.run x && r.run x

/-- Each comparison or lookup pays for reading its two registers
and for every bit step in its scan routine. -/
def visits (x : Tracks) : Program → ℕ
  | .atEnd j => j+1
  | .tag _ => 1
  | .lt a b => (a.tape x).length + (b.tape x).length +
      (borrow false (a.tape x) (b.tape x)).2
  | .bit a b => (a.tape x).length + (b.tape x).length +
      (lookup (a.tape x) (b.tape x)).2
  | .neg p => p.visits x + 1
  | .and p r => p.visits x + r.visits x + 1

theorem correct (q : Request) (p : Program) : p.run (encode q) = true ↔ p.accepts q := by
  induction p with
  | atEnd j => simp [run,accepts,encode]
  | tag t => simp [run,accepts,encode]
  | lt a b => simp [run,accepts,(borrow_spec _ _ _).1,Register.correct]
  | bit a b => simp [run,accepts,(lookup_spec _ _).1,magnitude_bit,Register.correct]
  | neg p ih => simp [run,accepts,← ih]
  | and p r ih ik => simp [run,accepts,ih,ik]

theorem linear (p : Program) :
    ∃ k, ∀ (x : Tracks) (m : ℕ), FitsTracks x m → p.visits x ≤ k*(m+1) := by
  induction p with
  | atEnd j => exact ⟨j+1,fun _ _ _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  | tag t => exact ⟨1,fun _ _ _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  | lt a b | bit a b =>
    obtain ⟨i,hi⟩ := a.linear
    obtain ⟨j,hj⟩ := b.linear
    refine ⟨3*i+3*j+1,fun x m h => ?_⟩
    have := hi x m h
    have := hj x m h
    have := (borrow_spec false (a.tape x) (b.tape x)).2
    have := (lookup_spec (a.tape x) (b.tape x)).2
    rw [visits,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 3 j,one_mul]
    omega
  | neg p ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨i+1,fun x m h => ?_⟩
    have := hi x m h
    rw [visits,Nat.succ_mul]
    omega
  | and p r ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := ik
    refine ⟨i+j+1,fun x m h => ?_⟩
    have := hi x m h
    have := hj x m h
    rw [visits,Nat.succ_mul,Nat.add_mul]
    omega

def eq (a b : Register) := and (neg (lt a b)) (neg (lt b a))
def or (p r : Program) := neg (and (neg p) (neg r))
def choose (p t e : Program) := or (and p t) (and (neg p) e)
def ask (t : Kind) (a : Register) := and (tag t) (eq .parameter a)

@[simp] theorem accepts_eq (q : Request) (a b : Register) :
    (eq a b).accepts q ↔ a.value q = b.value q := by simp [eq,accepts]; omega

@[simp] theorem accepts_or (q : Request) (p r : Program) :
    (or p r).accepts q ↔ p.accepts q ∨ r.accepts q := by simp [or,accepts]; tauto

@[simp] theorem accepts_choose (q : Request) (p t e : Program) :
    (choose p t e).accepts q ↔ (p.accepts q ∧ t.accepts q) ∨
      (¬p.accepts q ∧ e.accepts q) := by simp [choose,accepts]

@[simp] theorem accepts_ask (q : Request) (t : Kind) (a : Register) :
    (ask t a).accepts q ↔ q.kind = t ∧ q.arg = a.value q := by
  rw [ask,accepts,accepts_eq]
  rfl

end Program

end PlanarHgas.Circuits.FO.Serial
