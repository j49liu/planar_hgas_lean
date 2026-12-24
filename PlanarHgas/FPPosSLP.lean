import PlanarHgas.FPGenQuery
import PlanarHgas.HermiteFP
import PlanarHgas.FPForward

/-! The binary reductions to PosSLP, including parsing, validation,
Hermite reduction, gate generation, compilation and serialization. -/
namespace PlanarHgas.BitModel
open BitWords

theorem signProgram_fp : FP (fun t : Lists => signProgram t.1 t.2) := by
  have h := DenseRat.Binary.hermite_fp
  have hg := denseQuery_fp.comp ((h.snd.pair h.fst).pair (FP.const 1))
  apply (validPair_fp.cond hg (.const zeroProgram)).congr
  intro t
  rw [signProgram]

theorem integralToProgram_fp : FP integralToProgram := by
  apply (readPair_fp.option (.const zeroProgram) (signProgram_fp.comp FP.id.snd)).congr
  intro w
  unfold integralToProgram
  cases readPair w with
  | none => rfl
  | some p => cases p; rfl

theorem gasToProgram_fp : FP gasToProgram := integralToProgram_fp.comp gasToIntegral_fp

theorem intsign_reduces_posSLP : Reduces intsign Slp.Emit.posSLP :=
  ⟨integralToProgram,integralToProgram_fp,integralToProgram_spec⟩

theorem hgas_reduces_posSLP : Reduces hgas Slp.Emit.posSLP :=
  ⟨gasToProgram,gasToProgram_fp,gasToProgram_spec⟩

theorem algsum_reduces_posSLP : Reduces algsum Slp.Emit.posSLP :=
  algsum_reduces_hgas.trans hgas_reduces_posSLP

theorem ssr_reduces_posSLP : Reduces ssr Slp.Emit.posSLP :=
  ssr_reduces_hgas.trans hgas_reduces_posSLP

end PlanarHgas.BitModel
