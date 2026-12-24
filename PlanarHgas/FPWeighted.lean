import PlanarHgas.FPWeightedTests
import PlanarHgas.FPReverse
import PlanarHgas.FPPosSLP

/-! Polynomial-cost maps for weighted homogeneous stability on binary words. -/
namespace PlanarHgas.BitModel
open Quasi.Input BitWords

theorem evenWeight_fp :
    FP (fun t => decide (Even (data (legal t)).p ∨ Even (data (legal t)).q)) := by
  apply (((weightP_fp.comp legal_fp).odd.not).or
    (weightQ_fp.comp legal_fp).odd.not).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

theorem answerField_fp : FP answerField :=
  integralToGas_fp.comp (pairBits_fp.comp fixedPair_fp)

theorem weightedToGas_fp : FP (fun t => weightedToGas (data (legal t))) := by
  apply (rotates_fp.cond (evenWeight_fp.cond (.const (answerField false)) output_fp)
    (answerField_fp.comp goodRays_fp)).congr
  intro x
  simp only [weightedToGas,decide_eq_true_eq]

theorem processQuasi_fp {A : Type} [Width A] {f : Data → A} (fallback : A)
    (hf : FP (fun t => f (data (legal t)))) :
    FP (fun w => (readQuasi w).elim fallback (fun h => f h.val)) := by
  apply (readQuasi_fp.option (.const fallback) (hf.comp FP.id.snd)).congr
  intro w
  cases readQuasi w with
  | none => rfl
  | some h => simp [legal,data_unpack,h.property]

theorem quasiToGas_fp : FP quasiToGas := by
  apply (processQuasi_fp (answerField false) weightedToGas_fp).congr
  intro w
  unfold quasiToGas
  cases readQuasi w <;> rfl

theorem qhgas_reduces_hgas : Reduces qhgas hgas :=
  ⟨quasiToGas,quasiToGas_fp,quasiToGas_spec⟩


theorem evenQuasi_fp : FP evenQuasi := by
  let f := fun h : Data => decide (Even h.p ∨ Even h.q) && !h.rotates && h.goodRays
  have hf : FP (fun t => f (data (legal t))) := (evenWeight_fp.and rotates_fp.not).and goodRays_fp
  apply (processQuasi_fp (f := f) false hf).congr
  intro w
  unfold evenQuasi
  cases readQuasi w <;> rfl

theorem even_quasi_inP :
    RunsInP (fun w => ∃ h, readQuasi w = some h ∧ (Even h.val.p ∨ Even h.val.q) ∧ h.val.gas) :=
  ⟨_,evenQuasi_fp,evenQuasi_spec⟩

theorem qhgas_reduces_algsum : Reduces qhgas algsum :=
  ⟨quasiToAlg,gasToAlg_fp.comp quasiToGas_fp,quasiToAlg_spec⟩

theorem qhgas_reduces_posSLP : Reduces qhgas Slp.Emit.posSLP :=
  ⟨quasiToProgram,gasToProgram_fp.comp quasiToGas_fp,quasiToProgram_spec⟩

theorem qhgas_inP_iff_hgas : RunsInP qhgas ↔ RunsInP hgas :=
  ⟨hgas_reduces_qhgas.inP,qhgas_reduces_hgas.inP⟩

theorem qhgas_inP_iff_algsum : RunsInP qhgas ↔ RunsInP algsum :=
  qhgas_inP_iff_hgas.trans hgas_inP_iff_algsum


theorem typeToAlg_fp (p q : ℕ) : FP (typeToAlg p q) := by
  have h : FP (fun x : Word × Weighted =>
      decide (x.2.1.1 = p ∧ x.2.1.2.1 = q)) := by
    apply ((FP.id.snd.fst.fst.neq (.const p)).and
      (FP.id.snd.fst.snd.fst.neq (.const q))).congr
    simp
  have r := (gasToAlg_fp.comp quasiToGas_fp).comp (A := Word × Weighted) FP.id.fst
  apply (readQuasi_fp.option (.const (algBits 0 []))
    (h.cond r (.const (algBits 0 [])))).congr
  intro w
  unfold typeToAlg
  cases readQuasi w with
  | none => rfl
  | some t => simp only [Option.map_some,Option.elim_some,unpackData,
      decide_eq_true_eq,quasiToAlg]

theorem type_reduces_algsum (p q : ℕ) : Reduces (qhgasAt p q) algsum :=
  ⟨_,typeToAlg_fp p q,typeToAlg_spec p q⟩

theorem type_inP_iff_algsum {p q : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) :
    RunsInP (qhgasAt p q) ↔ RunsInP algsum :=
  ⟨(algsum_reduces_type hp hq hc).inP,(type_reduces_algsum p q).inP⟩

end PlanarHgas.BitModel
