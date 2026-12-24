import PlanarHgas.Attraction
import PlanarHgas.Continuation

/-! A centre has a punctured neighbourhood filled with nonstationary periodic orbits. -/

namespace PlanarHgas
open Set Filter Topology

def PeriodicOrbit (V : Plane → Plane) (p : Plane) : Prop :=
  V p ≠ 0 ∧ (∀ t : ℝ, 0 ≤ t → t ∈ lifetime V p) ∧
    ∃ T > 0, ∀ t : ℝ, 0 ≤ t → trajectory V p (t + T) = trajectory V p t

def Centre (V : Plane → Plane) : Prop :=
  V 0 = 0 ∧ ∃ δ > 0, ∀ p : Plane, p ≠ 0 → length2 p < δ → PeriodicOrbit V p

variable {V : Plane → Plane} {p : Plane}

/-- A return to a regular starting point gives a period by uniqueness. -/
theorem periodicOrbit_of_return (hv : ContDiff ℝ 1 V) (hn : V p ≠ 0)
    (hf : ∀ t : ℝ, 0 ≤ t → t ∈ lifetime V p)
    {T : ℝ} (ht : 0 < T) (he : trajectory V p T = p) : PeriodicOrbit V p := by
  refine ⟨hn, hf, T, ht, ?_⟩
  intro t h
  have sol := (trajectory_segment hv (hf (t + T) (add_nonneg h ht.le))).shift ht.le
  rw [add_sub_cancel_right] at sol
  exact (sol.eq_trajectory hv (by simpa using he) (right_mem_Icc.mpr h)).symm

theorem PeriodicOrbit.returns (h : PeriodicOrbit V p) (hv : ContDiff ℝ 1 V) (B : ℝ) :
    ∃ t > B, 0 < t ∧ trajectory V p t = p := by
  obtain ⟨T, ht, he⟩ := h.2.2
  have rep (n : ℕ) : trajectory V p (n * T) = p := by
    induction n with
    | zero => simpa using trajectory_zero hv p
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, he _ (by positivity)]
      exact ih
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 B / T)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ((div_lt_iff₀ ht).mp hn)
  exact ⟨_, h₂, h₁, rep n⟩

theorem PeriodicOrbit.not_gas (h : PeriodicOrbit V p) (hv : ContDiff ℝ 1 V) (hn : p ≠ 0) :
    ¬ GAS V := by
  intro hg
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((hg.2.2 p).eventually (Metric.ball_mem_nhds 0 (norm_pos_iff.mpr hn)))
  obtain ⟨T,hT,_,he⟩ := h.returns hv B
  have := hB T hT.le
  simp [he] at this

end PlanarHgas
