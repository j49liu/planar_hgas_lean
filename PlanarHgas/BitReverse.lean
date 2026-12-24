import PlanarHgas.IntegralTerms
import PlanarHgas.BitAlgSum
import PlanarHgas.GasIntegralSize
import PlanarHgas.IntegralProgramSize

/-! Complete the equivalences of acceptance on binary words and bound
the length of the sign program written for a field. -/
namespace PlanarHgas.BitWords
open DenseRat Slp.Emit

def integralToAlg (w : Word) : Word :=
  match readPair w with
  | none => algBits 0 []
  | some (a,d) => algBits 0 (integralTerms a d)

theorem integralToAlg_spec (w : Word) : intsign w ↔ algsum (integralToAlg w) := by
  cases h : readPair w with
  | none =>
    simp [intsign,h,integralToAlg,algsum_algBits,AlgSum.accepts,value_nil]
  | some p =>
    obtain ⟨a,d⟩ := p
    simp only [intsign,h,Option.some.injEq,exists_eq_left',integralToAlg,algsum_algBits]
    exact integralTerms_spec a d

def gasToAlg (w : Word) : Word := integralToAlg (gasToIntegral w)

theorem gasToAlg_spec (w : Word) : hgas w ↔ algsum (gasToAlg w) :=
  (gasToIntegral_spec w).trans (integralToAlg_spec _)

theorem gasToProgram_length (w : Word) :
    (gasToProgram w).length ≤ hermiteWordBound (GasInput.integralCost w.length) :=
  (integralToProgram_length _).trans (hermiteWordBound_mono (gasToIntegral_length w))

end PlanarHgas.BitWords
