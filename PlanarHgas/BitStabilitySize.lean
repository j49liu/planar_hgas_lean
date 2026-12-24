import PlanarHgas.BitStability
import PlanarHgas.BitReverseSize
import PlanarHgas.BitAlgLength

/-! Output lengths of the Lyapunov stability reductions on binary words.
The rotating branch uses the widths of the original field coefficients.
The weak comparison adds one subtraction gate to the strict comparison. -/

namespace PlanarHgas.BitWords

open DenseRat GasInput Slp Slp.Emit IntegralField

theorem rotation_listBits {w : Word} {h : FieldData} {a d : List ℤ}
    (hw : readField w = some h) (hr : rotation h = some (a,d)) :
    listBits d + listBits a ≤ integralCost w.length := by
  have hp : rotatingPair h.2.1 h.2.2 = (a,d) := by
    unfold rotation at hr
    split at hr
    · split at hr
      · contradiction
      · exact Option.some.inj hr
    · contradiction
  have hs := rotatingPair_size _ _ (readField_widths hw)
  rw [hp] at hs
  exact (readPair_listBits (readPair_pairBits (a,d))).trans hs

private theorem small_sum (L : ℕ) : 14 ≤ reverseCost (integralCost L) := by
  have hn : 2 ≤ integralCost L := by unfold integralCost; dsimp only; omega
  have hl := Nat.le_mul_of_pos_right (integralCost L)
    (Nat.succ_pos (2 * residueTermCost (integralCost L)
      (hermiteBits (integralCost L) (integralCost L))))
  exact Nat.add_le_add_left (hn.trans hl) 12

theorem hlsToAlg_length (w : Word) :
    (hlsToAlg w).length ≤ reverseCost (integralCost w.length) := by
  have hzero := (show (algBits 0 []).length ≤ 14 by decide).trans (small_sum w.length)
  have hneg := (show (algBits (-1) []).length ≤ 14 by decide).trans (small_sum w.length)
  cases hw : readField w with
  | none => rw [hlsToAlg,hw]; exact hzero
  | some h =>
    simp only [hlsToAlg,hw]
    cases hr : rotation h with
    | none =>
      rw [stabilitySum,hr]
      dsimp only
      split
      · exact hneg
      · exact hzero
    | some p =>
      obtain ⟨a,d⟩ := p
      rw [stabilitySum,hr]
      dsimp only
      split
      · exact hneg
      · exact integralTerms_length (rotation_listBits hw hr)

/-- Re-encoding a parsed sum preserves the resulting field even when
the input used padded numbers or unreduced rational endpoints. -/
theorem algToGas_reencode {w : Word} {b : ℚ} {ts : List Summand}
    (hw : readAlg w = some (b,ts)) : algToGas (algBits b ts) = algToGas w := by
  simp only [algToGas,algToIntegral,readAlg_algBits,hw]

private theorem algToGas_le {w : Word} {L : ℕ} (hw : w.length ≤ L) :
    (algToGas w).length ≤ fieldCost (algIntegralCost L) := by
  have hi := algIntegralCost_mono hw
  apply (algToGas_length w).trans
  unfold fieldCost
  gcongr

/-- The extra fourteen bits cover the fixed positive constant used
on malformed words, invalid labels and sums equal to zero. -/
theorem algToHls_length (w : Word) :
    (algToHls w).length ≤ fieldCost (algIntegralCost (w.length + 14)) := by
  have hu : unstable.length ≤ fieldCost (algIntegralCost (w.length + 14)) :=
    algToGas_le ((show (algBits 1 []).length ≤ 14 by decide).trans (Nat.le_add_left _ _))
  cases hw : readAlg w with
  | none => rw [algToHls,hw]; exact hu
  | some p =>
    obtain ⟨b,ts⟩ := p
    rw [algToHls,hw]
    dsimp only
    split
    · rw [algToGas_reencode hw]
      exact algToGas_le (Nat.le_add_right _ _)
    · exact hu

def weakWordBound (L : ℕ) :=
  let n := hermiteGateBound L + 1
  2 * (n * (4 * n + 8)) + 15 * n

theorem weakProgram_length {a d : List ℤ} {L : ℕ} (hv : (pair (a,d)).valid)
    (hl : listBits d + listBits a ≤ L) : (weakProgram a d).length ≤ weakWordBound L := by
  have hg : hermiteGateBound (listBits d + listBits a) ≤ hermiteGateBound L :=
    queryCost_mono hl (hermiteBits_mono hl hl) (hermiteBits_mono hl hl)
  have hn := (hermiteQuery_spec (d := d) (a := a) (σ := -1) hv (Or.inr rfl)).1.trans hg
  refine (programBits_bound (nonpositive (hermiteQuery d a (-1)).2)).trans ?_
  unfold weakWordBound
  dsimp only
  gcongr

theorem hlsToProgram_length (w : Word) :
    (hlsToProgram w).length ≤ weakWordBound (integralCost w.length) := by
  have hz : zeroProgram.length ≤ weakWordBound (integralCost w.length) := by
    apply (zeroProgram_length (integralCost w.length)).trans
    unfold weakWordBound hermiteWordBound
    dsimp only
    gcongr <;> omega
  cases hw : readField w with
  | none => rw [hlsToProgram,hw]; exact hz
  | some h =>
    simp only [hlsToProgram,hw]
    cases hr : rotation h with
    | none =>
      rw [stabilityProgram,hr]
      dsimp only
      split
      · exact Nat.zero_le _
      · exact hz
    | some p =>
      obtain ⟨a,d⟩ := p
      rw [stabilityProgram,hr]
      exact weakProgram_length (rotation_some hr).1 (rotation_listBits hw hr)

end PlanarHgas.BitWords
