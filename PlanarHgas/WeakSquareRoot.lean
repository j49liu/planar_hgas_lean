import PlanarHgas.StackClassification

/-! Weak to strict comparison for signed square-root sums. Invalid
encodings reject, even when the totalized reduction sends them to zero. -/
namespace PlanarHgas.BitWords

def ssrWeak (w : Word) : Prop :=
  ∃ p, readSsr w = some p ∧ (∀ t ∈ p.2, 0 < t.2) ∧ ssrValue p.1 p.2 ≤ 0

def ssrEqual (w : Word) :=
  ((readSsr w).map (fun p => positiveRadicands p.2)).getD false && algZero (ssrToAlg w)

theorem ssrEqual_spec (w : Word) :
    ssrEqual w = true ↔
      ∃ p, readSsr w = some p ∧ (∀ t ∈ p.2, 0 < t.2) ∧ ssrValue p.1 p.2 = 0 := by
  cases h : readSsr w with
  | none => simp [ssrEqual,h]
  | some p =>
    obtain ⟨b,ts⟩ := p
    by_cases ha : ∀ t ∈ ts, 0 < t.2
    · have hval := sqrtSummands_value b ts ha
      have he := (positiveRadicands_iff ts).mpr ha
      simp [ssrEqual,h,he,ssrToAlg,algZero_spec,readAlg_algBits,-Prod.forall]
      exact ⟨fun h => ⟨ha,AlgSum.unique hval h⟩,fun h => h.2 ▸ hval⟩
    · simp [ssrEqual,h,positiveRadicands_iff,ha,-Prod.forall]

def weakToStrict (w : Word) : Word := if ssrEqual w then ssrBits (-1) [] else w

theorem weakToStrict_spec (w : Word) : ssrWeak w ↔ ssr (weakToStrict w) := by
  have h : ssrWeak w ↔ ssr w ∨ ssrEqual w = true := by
    rw [ssrEqual_spec]
    simp only [ssrWeak,ssr,le_iff_lt_or_eq,and_or_left,exists_or]
  rw [h,weakToStrict]
  split
  · simp [*,ssr_ssrBits,ssrValue]
  · simp [*]

end PlanarHgas.BitWords

namespace PlanarHgas.BitModel
open BitWords

theorem ssrEqual_fp : FP ssrEqual :=
  ((readSsr_fp.mapOption (radicands_fp.comp FP.id.snd)).getD (.const false)).and
    (algZero_fp.comp ssrToAlg_fp)

theorem weak_reduces_ssr : Reduces ssrWeak ssr :=
  ⟨weakToStrict, ssrEqual_fp.cond (.const _) FP.id, weakToStrict_spec⟩

theorem weak_to_signed : Stack.Graph.ManyOne ssrWeak ssr := weak_reduces_ssr.machine.graph

end PlanarHgas.BitModel
