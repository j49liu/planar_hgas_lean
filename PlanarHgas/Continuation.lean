import PlanarHgas.Trajectory
import PlanarHgas.Extension

/-! The maximal forward interval and continuation of bounded trajectories. -/

namespace PlanarHgas

open Set

variable {V : Plane → Plane} {p : Plane} {T : ℝ}

/-- No attainable time is the last time of a maximal forward solution. -/
theorem lifetime_extend (hV : ContDiff ℝ 1 V) (ht : T ∈ lifetime V p) :
    ∃ S ∈ lifetime V p, T < S := by
  obtain ⟨hT, z, hz, sol⟩ := ht
  obtain ⟨δ, hδ, extend⟩ := uniform_extension hV ‖z T‖
  obtain ⟨w, hw, hwsol⟩ := extend z T hT sol le_rfl
  exact ⟨T + δ, ⟨add_nonneg hT hδ.le, w, hw.trans hz, hwsol⟩, lt_add_of_pos_right T hδ⟩

/-- The derivative is taken from the right at time zero and on both sides later. -/
theorem trajectory_deriv (hV : ContDiff ℝ 1 V) (ht : T ∈ lifetime V p) :
    HasDerivWithinAt (trajectory V p) (V (trajectory V p T)) (lifetime V p) T := by
  obtain ⟨S, hs, hTS⟩ := lifetime_extend hV ht
  have sol := trajectory_segment hV hs
  rcases ht.1.eq_or_lt with rfl | hT
  · exact (sol.start hV.continuous ⟨le_rfl, hTS⟩).mono (fun _ hu => hu.1)
  · exact (sol.2 T ⟨hT, hTS⟩).hasDerivWithinAt

/-- A maximal forward interval is either the full half-line or open at a finite
positive upper endpoint. -/
theorem lifetime_dichotomy (hV : ContDiff ℝ 1 V) (p : Plane) :
    lifetime V p = Ici 0 ∨ ∃ T > 0, lifetime V p = Ico 0 T := by
  by_cases hb : BddAbove (lifetime V p)
  · have strict (t : ℝ) (ht : t ∈ lifetime V p) : t < sSup (lifetime V p) := by
      obtain ⟨s, hs, hts⟩ := lifetime_extend hV ht
      exact hts.trans_le (le_csSup hb hs)
    have h0 := zero_mem_lifetime V p
    refine Or.inr ⟨sSup (lifetime V p), strict 0 h0, ?_⟩
    ext t
    constructor
    · exact fun ht => ⟨ht.1, strict t ht⟩
    · intro ht
      obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ ht.2
      exact lifetime_down hs ⟨ht.1, hts.le⟩
  · left
    ext t
    refine ⟨fun ht => ht.1, fun ht => ?_⟩
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hb t
    exact lifetime_down hs ⟨ht, hts.le⟩

/-- A uniform bound on the trajectory gives a common positive continuation
time at every attainable endpoint. Iterating it reaches every finite time. -/
theorem lifetime_of_bounded (hV : ContDiff ℝ 1 V) {B : ℝ}
    (hb : ∀ t ∈ lifetime V p, ‖trajectory V p t‖ ≤ B) :
    ∀ t : ℝ, 0 ≤ t → t ∈ lifetime V p := by
  obtain ⟨δ, hδ, extend⟩ := uniform_extension hV B
  have steps (n : ℕ) : (n : ℝ) * δ ∈ lifetime V p := by
    induction n with
    | zero => simpa using zero_mem_lifetime V p
    | succ n ih =>
      obtain ⟨w, hw, sol⟩ := extend (trajectory V p) _ ih.1
        (trajectory_segment hV ih) (hb _ ih)
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ⟨add_nonneg ih.1 hδ.le, w, hw.trans (trajectory_zero hV p), sol⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  exact lifetime_down (steps n) ⟨ht, ((div_lt_iff₀ hδ).mp hn).le⟩

end PlanarHgas
