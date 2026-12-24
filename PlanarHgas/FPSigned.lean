import PlanarHgas.FPSquareRoot
import PlanarHgas.FPAlgebraic

/-! The signed square-root reduction, including totalization on malformed inputs. -/
namespace PlanarHgas.BitModel
open BitWords

theorem ssrToAlg_fp : FP ssrToAlg := by
  let process : ℤ × List SsrTerm → Word := fun p =>
    if positiveRadicands p.2 then algBits p.1 (p.2.map sqrtSummand) else algBits 0 []
  have h : FP process :=
    (radicands_fp.comp FP.id.snd).cond
      (algBits_fp.comp (FP.id.fst.incl.pair (sqrtSummand_fp.map.comp FP.id.snd)))
      (.const _)
  apply (readSsr_fp.option (FP.const (algBits 0 [])) (h.comp FP.id.snd)).congr
  intro w
  unfold ssrToAlg
  cases readSsr w with
  | none => rfl
  | some p =>
    obtain ⟨b,ts⟩ := p
    rfl

theorem ssr_reduces : Reduces ssr algsum :=
  ⟨ssrToAlg, ssrToAlg_fp, ssrToAlg_spec⟩

end PlanarHgas.BitModel
