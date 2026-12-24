import PlanarHgas.BitAlgSum

/-!
# Signed square-root sums as binary ALGSUM instances

The signed integer offset is followed by alternating integer weights and
radicands. The radicands must be strictly positive. Each valid radicand
`a` becomes the root of `X² - a` isolated by the interval `(0, a + 1)`.
-/

namespace PlanarHgas.BitWords

open DenseRat Slp.Emit

/-- A term consists of its signed integer weight and its integer radicand. -/
abbrev SsrTerm := ℤ × ℤ

def ssrBlocks : List SsrTerm → List Word
  | [] => []
  | (c,a) :: ts => intWord c :: intWord a :: ssrBlocks ts

def ssrBits (b : ℤ) (ts : List SsrTerm) : Word := pack (intWord b :: ssrBlocks ts)

def readSsrTerms : List Word → Option (List SsrTerm)
  | [] => some []
  | [_] => none
  | u :: v :: ys => do
    let c ← readInt u
    let a ← readInt v
    return (c,a) :: (← readSsrTerms ys)

/-- Parse the signed blocks. Radicand positivity is tested separately. -/
def readSsr (w : Word) : Option (ℤ × List SsrTerm) := do
  let u :: ys ← unpack w | none
  let b ← readInt u
  return (b, ← readSsrTerms ys)

theorem readSsrTerms_ssrBlocks (ts : List SsrTerm) :
    readSsrTerms (ssrBlocks ts) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨c,a⟩ := t
    simp [ssrBlocks, readSsrTerms, readInt_intWord, ih]

theorem readSsr_ssrBits (b : ℤ) (ts : List SsrTerm) :
    readSsr (ssrBits b ts) = some (b,ts) := by
  simp [ssrBits, readSsr, unpack_pack, readInt_intWord, readSsrTerms_ssrBlocks]

def positiveRadicands (ts : List SsrTerm) : Bool := ts.all fun t => decide (0 < t.2)

theorem positiveRadicands_iff (ts : List SsrTerm) :
    positiveRadicands ts = true ↔ ∀ t ∈ ts, 0 < t.2 := by
  simp [positiveRadicands, List.all_eq_true]

/-- The real number compared to zero in the signed square-root-sum problem. -/
noncomputable def ssrValue (b : ℤ) (ts : List SsrTerm) : ℝ :=
  (b : ℝ) + ∑ i : Fin ts.length, ((ts.get i).1 : ℝ) * Real.sqrt (ts.get i).2

def ssr (w : Word) : Prop :=
  ∃ p, readSsr w = some p ∧ (∀ t ∈ p.2, 0 < t.2) ∧ ssrValue p.1 p.2 < 0

theorem ssr_ssrBits (b : ℤ) (ts : List SsrTerm) :
    ssr (ssrBits b ts) ↔ (∀ t ∈ ts, 0 < t.2) ∧ ssrValue b ts < 0 := by
  simp [ssr, readSsr_ssrBits]

def sqrtSummand (t : SsrTerm) : Summand :=
  ((t.1 : ℚ), [-t.2, 0, 1], 0, ((t.2 + 1 : ℤ) : ℚ))

theorem sqrtLabel_represents {a : ℤ} (ha : 0 < a) :
    (RootLabel.mk (intPoly [-a,0,1]) 0 ((a + 1 : ℤ) : ℚ)).represents (Real.sqrt a) := by
  have h : (0 : ℝ) < a := by exact_mod_cast ha
  have he (t : ℝ) : ((intPoly [-a,0,1]).map (algebraMap ℤ ℝ)).eval t = t ^ 2 - a := by
    simp [intPoly]
    ring
  have hub : (a : ℝ) < ((a : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (a : ℝ)]
  simp only [RootLabel.represents, he, Rat.cast_zero, Rat.cast_intCast, Int.cast_add,
    Int.cast_one, Rat.cast_add, Rat.cast_one, Set.mem_Ioo]
  refine ⟨⟨Real.sqrt_pos.mpr h, (Real.sqrt_lt h.le (by positivity)).mpr hub⟩, ?_,
    (sub_pos.mpr hub).ne', sub_eq_zero.mpr (Real.sq_sqrt h.le), ?_⟩
  · rw [zero_pow (by decide : 2 ≠ 0), zero_sub]
    exact neg_ne_zero.mpr h.ne'
  · intro y hy hy0
    rw [← sub_eq_zero.mp hy0, Real.sqrt_sq hy.1.le]

theorem sqrtSummands_value (b : ℤ) (ts : List SsrTerm) (ha : ∀ t ∈ ts, 0 < t.2) :
    (algInput b (ts.map sqrtSummand)).hasValue (ssrValue b ts) := by
  let e : Fin (ts.map sqrtSummand).length ≃ Fin ts.length := finCongr (List.length_map _)
  let f := fun i : Fin (ts.map sqrtSummand).length => Real.sqrt (ts.get (e i)).2
  have hget (i : Fin (ts.map sqrtSummand).length) :
      (ts.map sqrtSummand).get i = sqrtSummand (ts.get (e i)) := by
    rw [List.get_eq_getElem, List.getElem_map]
    rfl
  refine ⟨f, ?_, ?_⟩
  · intro i
    let s := (ts.map sqrtSummand).get i
    change (RootLabel.mk (intPoly s.2.1) s.2.2.1 s.2.2.2).represents (f i)
    unfold s
    rw [hget]
    exact sqrtLabel_represents (ha _ (List.get_mem ts (e i)))
  · change ssrValue b ts = (↑(b : ℚ) : ℝ) +
      ∑ i : Fin (ts.map sqrtSummand).length, (((ts.map sqrtSummand).get i).1 : ℝ) * f i
    rw [Rat.cast_intCast, ssrValue]
    congr 1
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [hget]
    simp only [sqrtSummand, Rat.cast_intCast, f]

/-- The zero sum is a valid no-instance for parse failures and invalid radicands. -/
def ssrToAlg (w : Word) : Word :=
  match readSsr w with
  | none => algBits 0 []
  | some (b,ts) =>
    if positiveRadicands ts then algBits b (ts.map sqrtSummand) else algBits 0 []

private theorem zeroAlg_value : (algInput 0 []).hasValue 0 :=
  ⟨fun _ => 0, fun i => Fin.elim0 i, by simp [algInput]⟩

theorem zeroAlg_reject : ¬algsum (algBits 0 []) := by
  rw [algsum_algBits, AlgSum.accepts_iff zeroAlg_value]
  exact lt_irrefl _

/-- Every output parses and has a represented value, including the fallback
used for malformed binary inputs and nonpositive radicands. -/
theorem ssrToAlg_valid (w : Word) :
    ∃ b ts x, readAlg (ssrToAlg w) = some (b,ts) ∧ (algInput b ts).hasValue x := by
  cases h : readSsr w with
  | none =>
    simp only [ssrToAlg, h]
    exact ⟨_, _, _, readAlg_algBits _ _, zeroAlg_value⟩
  | some p =>
    obtain ⟨b, ts⟩ := p
    simp only [ssrToAlg, h]
    split
    · rename_i ha
      exact ⟨_, _, _, readAlg_algBits _ _, sqrtSummands_value b ts
        ((positiveRadicands_iff ts).mp ha)⟩
    · exact ⟨_, _, _, readAlg_algBits _ _, zeroAlg_value⟩

theorem ssrToAlg_spec (w : Word) : ssr w ↔ algsum (ssrToAlg w) := by
  cases h : readSsr w with
  | none => simp [ssr, h, ssrToAlg, zeroAlg_reject]
  | some p =>
    obtain ⟨b, ts⟩ := p
    simp only [ssr, h, Option.some.injEq, exists_eq_left', ssrToAlg]
    by_cases ha : ∀ t ∈ ts, 0 < t.2
    · rw [if_pos ((positiveRadicands_iff ts).mpr ha), and_iff_right ha, algsum_algBits,
        AlgSum.accepts_iff (sqrtSummands_value b ts ha)]
    · rw [if_neg (mt (positiveRadicands_iff ts).mp ha)]
      exact iff_of_false (fun h => ha h.1) zeroAlg_reject

def ssrToIntegral (w : Word) : Word := algToIntegral (ssrToAlg w)

theorem ssrToIntegral_spec (w : Word) : ssr w ↔ intsign (ssrToIntegral w) :=
  (ssrToAlg_spec w).trans (algToIntegral_spec _)

def ssrToGas (w : Word) : Word := algToGas (ssrToAlg w)

theorem ssrToGas_spec (w : Word) : ssr w ↔ hgas (ssrToGas w) :=
  (ssrToAlg_spec w).trans (algToGas_spec _)

def ssrToProgram (w : Word) : Word := algToProgram (ssrToAlg w)

theorem ssrToProgram_spec (w : Word) : ssr w ↔ posSLP (ssrToProgram w) :=
  (ssrToAlg_spec w).trans (algToProgram_spec _)

end PlanarHgas.BitWords
