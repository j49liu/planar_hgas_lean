import PlanarHgas.FPReadProgram
import PlanarHgas.FPWeak
import PlanarHgas.FPWeighted
import PlanarHgas.BitRealCertificate

/-! The two orientations of the existential gate equations. The program
validity check is also polynomial on malformed inputs. -/
namespace PlanarHgas.BitModel
open BitWords RealCertificate Slp.Emit

theorem encode_fp (s : Bool) : FP (RealCertificate.encode s) := by
  apply (readProgram_fp.option (.const [!s])
    ((FP.const s).cons FP.id.fst)).congr
  intro w
  unfold RealCertificate.encode
  cases readProgram w <;> rfl

theorem gasSentence_fp (s : Bool) : FP (gasSentence s) :=
  (encode_fp s).comp gasToProgram_fp

theorem hlsSentence_fp (s : Bool) : FP (hlsSentence s) :=
  (encode_fp s).comp hlsToProgram_fp

theorem real_both {P : Word → Prop} (h : Reduces P posSLP) :
    Reduces P accepts ∧ Reduces (fun w => ¬ P w) accepts := by
  obtain ⟨f,hf,e⟩ := h
  refine ⟨⟨_,(encode_fp true).comp hf,fun w => ?_⟩,⟨_,(encode_fp false).comp hf,fun w => ?_⟩⟩
  · rw [encode_spec,e]
    rfl
  · dsimp only
    rw [encode_spec,e]
    rfl

theorem hgas_real : Reduces hgas accepts ∧ Reduces (fun w => ¬hgas w) accepts :=
  real_both hgas_reduces_posSLP

theorem hls_real : Reduces hls accepts ∧ Reduces (fun w => ¬hls w) accepts :=
  real_both hls_reduces_posSLP

end PlanarHgas.BitModel
