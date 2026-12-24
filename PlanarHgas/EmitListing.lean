import PlanarHgas.EmitDense

/-! An executable listing of the generated program. Instruction k appends
a new register and can read registers 0 through k, where k starts at zero. -/

namespace PlanarHgas.Slp.Emit

abbrev Instruction := Op × ℕ × ℕ

private def prepend : {n : ℕ} → Program n → List Instruction → List Instruction
  | _, .one, acc => acc
  | _, .step p op i j, acc => prepend p ((op, i.val, j.val) :: acc)

def listing {n : ℕ} (p : Program n) := prepend p []

private def appendGate (p : Option (Σ n, Program n)) (g : Instruction) :
    Option (Σ n, Program n) := do
  let ⟨n,q⟩ ← p
  if h : g.2.1 < n+1 ∧ g.2.2 < n+1 then
    some ⟨n+1, q.step g.1 ⟨_,h.1⟩ ⟨_,h.2⟩⟩
  else none

/-- Reject forward references. The first register is the constant 1. -/
def readListing (xs : List Instruction) : Option (Σ n, Program n) :=
  xs.foldl appendGate (some ⟨0,.one⟩)

variable {n : ℕ}

/-- Evaluate the rational circuit in one pass, keeping earlier results.
The flag detects a zero divisor at any gate, including unused outputs. -/
def evaluate : {n : ℕ} → Circuit n → Bool × Vector ℚ (n + 1)
  | _, .one => (true, Vector.singleton 1)
  | _, .step p op i j =>
    let (ok, v) := evaluate p
    let a := v[i.val]
    let b := v[j.val]
    (ok && decide (op = .div → b ≠ 0), v.push (op.apply a b))

theorem evaluate_spec (p : Circuit n) :
    ((evaluate p).1 = true ↔ p.Valid) ∧
      ∀ i : Fin (n+1), (evaluate p).2[i.val] = p.val i := by
  induction p with
  | one =>
    refine ⟨by simp [evaluate, Circuit.Valid], fun i => ?_⟩
    have h : i = 0 := by omega
    subst i; rfl
  | @step n p op i j ih =>
    constructor
    · simp only [evaluate, Bool.and_eq_true, decide_eq_true_eq, ih.1, ih.2, Circuit.Valid]
    · intro k
      induction k using Fin.lastCases with
      | last =>
        simp only [evaluate, Fin.val_last, Vector.getElem_push_eq, ih.2, Circuit.val,
          Fin.lastCases_last]
      | cast k =>
        simp only [evaluate, Fin.val_castSucc, Vector.getElem_push_lt k.isLt, ih.2, Circuit.val,
          Fin.lastCases_castSucc]

def checkOutput (b : Bank) : Option ℚ :=
  let (ok, v) := evaluate b.code
  if ok then some v[b.size] else none

theorem checkOutput_spec (b : Bank) (h : b.code.Valid) :
    checkOutput b = some b.code.output := by
  have he := evaluate_spec b.code
  simp only [checkOutput, he.1.mpr h, if_true]
  exact congrArg some (he.2 (Fin.last _))

private theorem prepend_append (p : Program n) (xs ys : List Instruction) :
    prepend p (xs ++ ys) = prepend p xs ++ ys := by
  induction p generalizing xs with
  | one => rfl
  | step p op i j ih => exact ih ((op, i.val, j.val) :: xs)

private theorem listing_step (p : Program n) (op : Op) (i j : Fin (n+1)) :
    listing (p.step op i j) = listing p ++ [(op,i.val,j.val)] :=
  prepend_append p [] _

theorem read_listing (p : Program n) : readListing (listing p) = some ⟨n,p⟩ := by
  induction p with
  | one => rfl
  | step p op i j ih =>
    rw [listing_step, readListing, List.foldl_append, ← readListing, ih]
    simp [appendGate]
    omega

theorem listing_length (p : Program n) : (listing p).length = n := by
  induction p with
  | one => rfl
  | step p op i j ih => simp [listing_step, ih]

/-- Two bits encode the opcode. Each address uses its binary magnitude
plus a unary length and one delimiter. -/
def instructionBits (g : Instruction) : ℕ :=
  2 + (2 * (g.2.1.log2 + 1) + 1) + (2 * (g.2.2.log2 + 1) + 1)

def listingBits (xs : List Instruction) : ℕ := (xs.map instructionBits).sum

theorem listing_bits (p : Program n) : listingBits (listing p) ≤ n * (4*n + 8) := by
  induction p with
  | one => exact Nat.zero_le _
  | @step k p op i j ih =>
    rw [listing_step, listingBits, List.map_append, List.sum_append, ← listingBits]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, instructionBits]
    have hi : i.val.log2 ≤ i.val := Nat.log2_le_self _
    have hj : j.val.log2 ≤ j.val := Nat.log2_le_self _
    rw [show (k+1) * (4 * (k+1) + 8) = k * (4*k + 8) + 8*k + 12 by ring]
    omega

def denseListing (d a : List ℤ) (σ : ℤ) := listing (denseQuery d a σ).2

theorem denseListing_spec {d a : List ℤ} {σ : ℤ} (hv : (input d a).valid)
    (hs : ((DenseRat.intPoly d).map (algebraMap ℤ ℂ)).Separable) (hσ : σ = 1 ∨ σ = -1) :
    let xs := denseListing d a σ
    let N := gateBound (listBits d + listBits a)
    xs.length ≤ N ∧ listingBits xs ≤ N * (4*N + 8) ∧
      ∃ p, readListing xs = some p ∧ (0 < (σ : ℝ) * (input d a).value ↔ p.2.positive) := by
  intro xs N
  have hn := denseQuery_bound hv hs hσ
  refine ⟨(listing_length _).trans_le hn, (listing_bits _).trans ?_,
    denseQuery d a σ, read_listing _, (denseQuery_spec hv hs hσ).2⟩
  exact Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _)

end PlanarHgas.Slp.Emit
