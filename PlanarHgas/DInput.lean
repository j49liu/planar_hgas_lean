import PlanarHgas.DArithmetic

/-! Binary input parameters for a three-level sign test. An invalid
program receives the integer zero. Only its residues will be used. -/
namespace PlanarHgas.CHR
open BitWords Slp Slp.Emit BitModel Polynomial

def gateCount (w : Word) : ℕ := ((readProgram w).map Sigma.fst).getD 0
def scaleLimit (w : Word) := cutoff (gateCount w)
def outputOf (w : Word) : ℤ := (readProgram w).elim 0 (fun p => p.2.output)

theorem gateCount_small : Small gateCount := by
  refine ⟨gateCount_fp.getD (.const 0),X,fun w => ?_⟩
  rw [eval_X,gateCount]
  cases e : readProgram w with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨n,p⟩ := p
    exact (gate_count_le e).trans (length_le w)

theorem scaleLimit_fp : FP scaleLimit := by
  apply (((Small.const 2).mul gateCount_small).add (.const 11)).powTwo.congr
  simp [scaleLimit,cutoff_eq]

theorem scaleLimit_pos (w : Word) : 0 < scaleLimit w := cutoff_pos _

theorem valid_sign (w : Word) : posSLP w ↔ firstTest (scaleLimit w) (outputOf w) := by
  unfold posSLP scaleLimit gateCount outputOf
  cases h : readProgram w with
  | none =>
    simp only [Option.map_none,Option.getD_none,Option.elim_none]
    rw [firstTest_spec (cutoff_pos _) (by simp)]
    simp
  | some p =>
    obtain ⟨n,p⟩ := p
    simp [firstTest_program]


def readMod (t : Word × ℕ) :=
  ((readProgram t.1).map (fun p => (ModEval.result (t.2,code p)).toNat)).getD 0

theorem readMod_fp : FP readMod := by
  have h := readProgram_fp.comp (A := Word × ℕ) FP.id.fst
  apply (h.option (.const 0) (ModEval.result_fp.toNat.comp
    (FP.id.fst.snd.pair FP.id.snd))).congr
  rintro ⟨w,i⟩
  unfold readMod
  dsimp only
  cases readProgram w <;> rfl

theorem readMod_spec (w : Word) {i : ℕ} (hi : 0 < i) :
    readMod (w,i) = (outputOf w % (i:ℤ)).toNat := by
  simp only [readMod,outputOf]
  cases readProgram w with
  | none => simp
  | some p => simp [code,ModEval.result_eq hi,residue_spec]

end PlanarHgas.CHR
