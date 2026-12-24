import PlanarHgas.SignQuery

namespace PlanarHgas.Slp

/-- The operations allowed after the initial constant one. -/
inductive Op where
  | add | sub | mul
  deriving DecidableEq, Repr

def Op.apply : Op → ℤ → ℤ → ℤ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- An instruction list in append order. The index counts gates after the
initial constant. Both operands of the next instruction refer to earlier
registers, and the same register can be read arbitrarily many times. -/
inductive Program : ℕ → Type where
  | one : Program 0
  | step {n : ℕ} (p : Program n) (op : Op) (i j : Fin (n + 1)) : Program (n + 1)

namespace Program

variable {n : ℕ}

def gates (_ : Program n) : ℕ := n

/-- A single forward pass, retaining all register values. -/
def values : {n : ℕ} → Program n → Vector ℤ (n + 1)
  | _, .one => Vector.singleton 1
  | _, .step p op i j =>
    let v := p.values
    v.push (op.apply v[i.val] v[j.val])

def val (p : Program n) (i : Fin (n + 1)) : ℤ := p.values[i.val]

def output (p : Program n) : ℤ := p.val (Fin.last n)

def positive (p : Program n) : Prop := 0 < p.output

@[simp] theorem val_old (p : Program n) (op : Op) (i j k : Fin (n + 1)) :
    (p.step op i j).val k.castSucc = p.val k := by
  unfold val
  rw [values]
  exact Vector.getElem_push_lt k.isLt

@[simp] theorem val_new (p : Program n) (op : Op) (i j : Fin (n + 1)) :
    (p.step op i j).val (Fin.last (n + 1)) = op.apply (p.val i) (p.val j) := by
  unfold val
  rw [values]
  exact Vector.getElem_push_eq

@[simp] theorem val_zero (p : Program n) : p.val 0 = 1 := by
  induction p with
  | one => rfl
  | step p op i j ih => exact (val_old p op i j 0).trans ih

/-- Preserve a register number across a block of k additional instructions. -/
def keep (i : Fin (n + 1)) (k : ℕ) : Fin (n + k + 1) := ⟨i.val, by omega⟩

@[simp] theorem keep_zero (i : Fin (n + 1)) : keep i 0 = i := rfl

@[simp] theorem keep_succ (i : Fin (n + 1)) (k : ℕ) :
    keep i (k + 1) = (keep i k).castSucc := rfl

/-- Negate or preserve the current output, according to a supplied sign.
The choice of opcode operands is independent of all register values. -/
def orient (p : Program n) (σ : ℤ) : Program (n + 2) :=
  let z := p.step .sub 0 0
  if σ = 1 then z.step .sub (Fin.last n).castSucc (Fin.last _)
  else z.step .sub (Fin.last _) (Fin.last n).castSucc

@[simp] theorem orient_old (p : Program n) (σ : ℤ) (i : Fin (n + 1)) :
    (p.orient σ).val i.castSucc.castSucc = p.val i := by
  unfold orient
  split <;> simp

theorem orient_output (p : Program n) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (p.orient σ).output = σ * p.output := by
  rcases hσ with rfl | rfl <;> simp [orient, output, Op.apply]

/-- Build an unsigned constant from k binary digits. The low digit is
handled after the higher digits, using a doubling and one more gate. -/
def appendDigits (p : Program n) : (k x : ℕ) → Program (n + 2 * k + 1)
  | 0, _ => p.step .sub 0 0
  | k + 1, x =>
    let a := p.appendDigits k (x / 2)
    let b := a.step .add (Fin.last _) (Fin.last _)
    b.step (if x % 2 = 0 then .mul else .add) (Fin.last _) 0

theorem appendDigits_old (p : Program n) (i : Fin (n + 1)) (k x : ℕ) :
    (p.appendDigits k x).val (keep i (2 * k + 1)) = p.val i := by
  induction k generalizing x with
  | zero => exact val_old p .sub 0 0 i
  | succ k ih =>
    rw [appendDigits]
    exact (val_old _ _ _ _ (keep i (2*k + 1)).castSucc).trans
      ((val_old _ _ _ _ (keep i (2*k + 1))).trans (ih (x / 2)))

theorem appendDigits_output (p : Program n) {k x : ℕ} (hx : x < 2 ^ k) :
    (p.appendDigits k x).output = (x : ℤ) := by
  induction k generalizing x with
  | zero =>
    have he : x = 0 := by rw [pow_zero] at hx; omega
    simp [he, appendDigits, output, Op.apply]
  | succ k ih =>
    rw [pow_succ] at hx
    have h := ih (x := x / 2) (by omega)
    unfold output at h ⊢
    rw [appendDigits]
    refine (val_new _ _ _ _).trans ?_
    simp only [val_new, val_zero, h]
    split <;> simp only [Op.apply] <;> omega

/-- Number of bits used for the magnitude, with a single zero digit for 0. -/
def width (x : ℤ) := x.natAbs.log2 + 1

/-- Append a signed integer without reading any earlier computed value. -/
def appendInt (p : Program n) (x : ℤ) : Program (n + 2 * width x + 3) :=
  (p.appendDigits (width x) x.natAbs).orient (if x < 0 then -1 else 1)

theorem appendInt_old (p : Program n) (i : Fin (n + 1)) (x : ℤ) :
    (p.appendInt x).val (keep i (2 * width x + 3)) = p.val i := by
  unfold appendInt
  rw [keep_succ, keep_succ, orient_old, appendDigits_old]

theorem appendInt_output (p : Program n) (x : ℤ) : (p.appendInt x).output = x := by
  unfold appendInt
  rw [orient_output _ (by split <;> simp), appendDigits_output _ (show x.natAbs < 2 ^ width x from Nat.lt_log2_self),
    Int.natCast_natAbs]
  split
  · rw [abs_of_neg (by assumption), neg_one_mul, neg_neg]
  · rw [abs_of_nonneg (by omega), one_mul]

theorem appendInt_gates (p : Program n) (x : ℤ) :
    (p.appendInt x).gates = p.gates + 2 * width x + 3 := rfl

end Program

end PlanarHgas.Slp
