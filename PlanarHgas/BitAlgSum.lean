import PlanarHgas.BitReductions
import PlanarHgas.DenseAlgSum
import PlanarHgas.SelectDisk

/-!
# The ALGSUM binary language and its forward reductions

An outer frame sequence contains the two signed integers for the rational
offset followed by one block per summand. Each summand block contains three
rational numbers (weight, left endpoint, right endpoint) followed by the
integer polynomial coefficients in ascending order. The decoder accepts
unreduced fractions with either sign of the denominator and rejects zero
denominators. Label validity is checked by the integral reduction.
-/

namespace PlanarHgas.BitWords

open DenseRat Slp.Emit

/-- The inner block of a single algebraic summand. -/
def summandBits (s : Summand) : Word :=
  let (c, a, l, r) := s
  pack (ratBlocks [c, l, r] ++ intBlocks a)

def readSummand (w : Word) : Option Summand := do
  let cn :: cd :: ln :: ld :: rn :: rd :: ys ← unpack w | none
  let c ← readRat cn cd
  let l ← readRat ln ld
  let r ← readRat rn rd
  let a ← readInts ys
  return (c, a, l, r)

theorem readSummand_summandBits (s : Summand) : readSummand (summandBits s) = some s := by
  obtain ⟨c, a, l, r⟩ := s
  simp [readSummand, summandBits, unpack_pack, ratBlocks, readRat_words, readInts_intBlocks]

/-- Encode the offset followed by a list of weighted labels. -/
def algBits (offset : ℚ) (ts : List Summand) : Word :=
  pack (intWord offset.num :: intWord offset.den :: ts.map summandBits)

def readAlg (w : Word) : Option (ℚ × List Summand) := do
  let bn :: bd :: ys ← unpack w | none
  let offset ← readRat bn bd
  let ts ← ys.mapM readSummand
  return (offset, ts)

private theorem readSummands (ts : List Summand) :
    (ts.map summandBits).mapM readSummand = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [readSummand_summandBits, ih]

theorem readAlg_algBits (offset : ℚ) (ts : List Summand) :
    readAlg (algBits offset ts) = some (offset, ts) := by
  simp [readAlg, algBits, unpack_pack, readRat_words, readSummands, -List.mapM_map]

/-- A parsed instance belongs to ALGSUM if its labels represent a strictly
negative weighted sum including the offset. -/
def algsum (w : Word) : Prop :=
  ∃ s, readAlg w = some s ∧ (algInput s.1 s.2).accepts

theorem algsum_algBits (offset : ℚ) (ts : List Summand) :
    algsum (algBits offset ts) ↔ (algInput offset ts).accepts := by
  simp [algsum, readAlg_algBits]

/-- Apply the geometric certificate after naming the two endpoints.
This keeps the bisection computation out of definitional equality. -/
theorem selectorSpec : DiskSelectorSpec selectDisk := by
  constructor
  intro a l r x h
  have hs : (RootLabel.mk (intPoly a) (selectDisk a l r).1 (selectDisk a l r).2).represents x :=
    bisectLabel_spec h (widthBits l r + sepBits a)
  have hw := selectDisk_width a l r
  generalize selectDisk a l r = p at hs hw ⊢
  obtain ⟨u,v⟩ := p
  exact disk_of_width a (u,v) x hs hw

theorem selectedIntegral_spec (b : ℚ) (ts : List Summand) :
    let q := pair (algIntegral selectDisk b ts)
    let s := algInput b ts
    q.valid ∧ (q.accepts ↔ s.accepts) ∧ (∀ x, s.hasValue x → q.value = -Real.pi * x) ∧
      q.D.natDegree ≤ s.degreeBound :=
  algIntegral_spec (select := selectDisk) selectorSpec b ts

/-- Parsing failures go to a fixed valid no-instance. Invalid labels are
also sent to a valid no-instance by `algIntegral`. -/
def algToIntegral (w : Word) : Word :=
  match readAlg w with
  | none => pairBits (GasInput.fixedPair false)
  | some (b, ts) => pairBits (algIntegral selectDisk b ts)

theorem algToIntegral_spec (w : Word) : algsum w ↔ intsign (algToIntegral w) := by
  cases h : readAlg w with
  | none => simp [algsum, h, algToIntegral, intsign_pairBits, (GasInput.fixed_spec false).2]
  | some p =>
    obtain ⟨b, ts⟩ := p
    simp only [algsum, h, Option.some.injEq, exists_eq_left', algToIntegral, intsign_pairBits]
    exact (selectedIntegral_spec b ts).2.1.symm

theorem algToIntegral_valid (w : Word) :
    ∃ p, readPair (algToIntegral w) = some p ∧ (pair p).valid := by
  cases h : readAlg w with
  | none =>
    rw [algToIntegral, h]
    exact ⟨_, readPair_pairBits _, (GasInput.fixed_spec false).1⟩
  | some p =>
    obtain ⟨b, ts⟩ := p
    rw [algToIntegral, h]
    exact ⟨_, readPair_pairBits _, (selectedIntegral_spec b ts).1⟩

def algToGas (w : Word) : Word := integralToGas (algToIntegral w)

theorem algToGas_spec (w : Word) : algsum w ↔ hgas (algToGas w) :=
  (algToIntegral_spec w).trans (integralToGas_spec _)

def algToProgram (w : Word) : Word := integralToProgram (algToIntegral w)

theorem algToProgram_spec (w : Word) : algsum w ↔ posSLP (algToProgram w) :=
  (algToIntegral_spec w).trans (integralToProgram_spec _)

end PlanarHgas.BitWords
