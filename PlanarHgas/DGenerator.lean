import PlanarHgas.DFirst
import PlanarHgas.CHCycleGap

/-! The first counting level supplies a cyclic enumeration for each prime.
The sentinel equals the input itself for a nonprime. -/
namespace PlanarHgas.CHR
open BitModel

noncomputable def generator (p : ℕ) :=
  leastIndex p (fun i => p.Prime ∧ i < p ∧ cycle p i)

theorem generator_one : DTime 1 generator := by
  apply Gap.first FP.id cycle_gap
  · intro p i
    split <;> simp
  · intro p i
    simp [Nat.factorial_ne_zero]

theorem generator_spec {p : ℕ} (hp : p.Prime) : generator p < p ∧ cycle p (generator p) := by
  obtain ⟨i,hi,he⟩ := cycle_exists hp
  have h : generator p ≤ i := least_le_of (And.intro hp (And.intro hi he))
  have hg := h.trans_lt hi
  exact (Or.resolve_left (least_spec p _) hg.ne).2

theorem generator_lt (p : ℕ) : generator p < p ↔ p.Prime := by
  refine ⟨fun h => ?_,fun hp => (generator_spec hp).1⟩
  exact (Or.resolve_left (least_spec p _) h.ne).1

end PlanarHgas.CHR
