import PlanarHgas.FPTraceRows
import PlanarHgas.FPRayFaces
import PlanarHgas.BitStability

/-! The equality test handles the boundary between strict and weak
stability. The other branches use either the four chart tests or the
conversion of a strict algebraic sum to a rotating field. -/
namespace PlanarHgas.BitModel.FirstCoefficients
open DenseRat TraceTest BitWords GasInput

variable (h : FirstCoefficients)
include h

theorem algToHls_fp : FP algToHls := by
  have hc := (checks_fp.comp (FP.id (A := ℚ × List Summand)).snd).and h.isZero_fp.not
  have hg := hc.cond (algToGas_fp.comp algBits_fp) (.const unstable)
  apply (readAlg_fp.option (.const unstable) (hg.comp FP.id.snd)).congr
  intro w
  unfold algToHls
  cases readAlg w with
  | none => rfl
  | some p => cases p; rfl

theorem hlsToAlg_fp : FP hlsToAlg := by
  have ht := (FP.const (0:ℚ)).pair integralTerms_fp
  have hc := (h.isZero_fp.comp ht).cond (.const (algBits (-1) [])) (algBits_fp.comp ht)
  have hr := stabilityFaces_fp.cond (.const (algBits (-1) [])) (.const (algBits 0 []))
  have hg := rotationLists_fp.option hr (hc.comp FP.id.snd)
  apply (processField_fp (algBits 0 []) hg).congr
  intro w
  unfold hlsToAlg
  cases readField w with
  | none => rfl
  | some g =>
    simp only [Option.elim_some,stabilitySum,rotation_arrays,stabilityFaces_arrays]
    cases rotation g with
    | none => rfl
    | some p => cases p; rfl

theorem hls_reduces_algsum : Reduces hls algsum :=
  ⟨hlsToAlg,h.hlsToAlg_fp,hlsToAlg_spec⟩

theorem algsum_reduces_hls : Reduces algsum hls :=
  ⟨algToHls,h.algToHls_fp,algToHls_spec⟩

end PlanarHgas.BitModel.FirstCoefficients
