import PlanarHgas.SlpPair
import PlanarHgas.SlpQuery

/-! Compile an entire shared rational program. Each rational gate appends
two or four integer gates, and all previous register pairs stay available. -/

namespace PlanarHgas.Slp

inductive RatOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr

namespace RatOp

variable {n : ℕ}

def apply : RatOp → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def cost : RatOp → ℕ
  | .add | .sub => 4
  | .mul | .div => 2

def emit (p : Program n) (a b : Pair n) : (op : RatOp) → Program (n + op.cost)
  | .add => p.combine .add a b
  | .sub => p.combine .sub a b
  | .mul => p.times a b
  | .div => p.times a b.swap

def result (n : ℕ) : (op : RatOp) → Pair (n + op.cost)
  | .add | .sub => Pair.last (n + 2)
  | .mul | .div => Pair.last n

theorem emit_old (op : RatOp) (p : Program n) (a b : Pair n) (i : Fin (n+1)) :
    (emit p a b op).val (Program.keep i op.cost) = p.val i := by
  cases op <;> simp only [emit, cost, Program.combine_old, Program.times_old]

theorem emit_correct (op : RatOp) {p : Program n} {a b : Pair n} {x y : ℚ}
    (ha : p.Represents a x) (hb : p.Represents b y) (hv : op = .div → y ≠ 0) :
    (emit p a b op).Represents (op.result n) (op.apply x y) := by
  cases op with
  | add => exact ha.add hb
  | sub => exact ha.sub hb
  | mul => exact ha.mul hb
  | div => exact ha.div hb (hv rfl)

end RatOp

/-- Rational source code with shared registers and the initial constant 1. -/
inductive Circuit : ℕ → Type where
  | one : Circuit 0
  | step {n : ℕ} (p : Circuit n) (op : RatOp) (i j : Fin (n + 1)) : Circuit (n + 1)

structure Compilation (n : ℕ) where
  size : ℕ
  code : Program size
  wires : Fin (n + 1) → Pair size

namespace Circuit

variable {n : ℕ}

def val : {n : ℕ} → Circuit n → Fin (n + 1) → ℚ
  | _, .one => fun _ => 1
  | _, .step p op i j => Fin.lastCases (op.apply (p.val i) (p.val j)) p.val

def output (p : Circuit n) : ℚ := p.val (Fin.last n)

/-- Every division performed by the source has a nonzero divisor. -/
def Valid : {n : ℕ} → Circuit n → Prop
  | _, .one => True
  | _, .step p op _ j => p.Valid ∧ (op = .div → p.val j ≠ 0)

/-- This compiler inspects opcodes and register numbers only. -/
def compile : {n : ℕ} → Circuit n → Compilation n
  | _, .one => ⟨0, .one, fun _ => ⟨0, 0⟩⟩
  | _, .step p op i j =>
    let b := p.compile
    ⟨b.size + op.cost, op.emit b.code (b.wires i) (b.wires j),
      Fin.lastCases (op.result b.size) (fun k => (b.wires k).keep op.cost)⟩

theorem compile_size (p : Circuit n) : p.compile.size ≤ 4 * n := by
  induction p with
  | one => exact Nat.le_refl 0
  | step p op i j ih =>
    have hc : op.cost ≤ 4 := by cases op <;> decide
    simp only [compile]
    omega

theorem compile_correct (p : Circuit n) (hv : p.Valid) (k : Fin (n + 1)) :
    p.compile.code.Represents (p.compile.wires k) (p.val k) := by
  induction p with
  | one => simp [compile, Program.Represents, val]
  | step p op i j ih =>
    obtain ⟨hp, hj⟩ := hv
    induction k using Fin.lastCases with
    | last =>
      simp only [compile, val, Fin.lastCases_last]
      exact op.emit_correct (ih hp i) (ih hp j) hj
    | cast k =>
      simp only [compile, val, Fin.lastCases_castSucc, Pair.keep, Program.Represents, RatOp.emit_old]
      exact ih hp k

/-- Append the sign test to the pair for the final rational register. -/
def query (p : Circuit n) (q : ℕ) (σ : ℤ) : Program (p.compile.size + 1 + q + 6) :=
  let a := p.compile.wires (Fin.last n)
  p.compile.code.query a.num a.den q σ

theorem query_gates (p : Circuit n) (q : ℕ) (σ : ℤ) :
    (p.query q σ).gates ≤ 4 * n + q + 7 := by
  unfold Program.gates
  have := compile_size p
  omega

/-- The PosSLP output sign agrees with the separated target, assuming
the source rational output approximates it to the prescribed accuracy. -/
theorem query_positive (p : Circuit n) (hv : p.Valid) {q : ℕ} {s : ℝ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1)
    (hsep : s = 0 ∨ 1 / (2 : ℝ) ^ (2 ^ q : ℕ) ≤ |s|)
    (herr : |(p.output : ℝ) - s| ≤ 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ)) :
    0 < (σ : ℝ) * s ↔ (p.query q σ).positive := by
  have h := p.compile_correct hv (Fin.last n)
  unfold query
  apply Program.query_positive _ _ _ hσ h.1 hsep
  unfold output at herr
  rw [← h.2] at herr
  push_cast at herr
  exact herr

theorem intsign_positive (p : Circuit n) (hv : p.Valid) {q : ℕ} {s : ℝ}
    (hsep : s = 0 ∨ 1 / (2 : ℝ) ^ (2 ^ q : ℕ) ≤ |s|)
    (herr : |(p.output : ℝ) - s| ≤ 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ)) :
    s < 0 ↔ (p.query q (-1)).positive := by
  simpa using p.query_positive hv (σ := -1) (Or.inr rfl) hsep herr

end Circuit

end PlanarHgas.Slp
