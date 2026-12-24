import PlanarHgas.Segments
import Mathlib.Analysis.ODE.PicardLindelof

/-! Uniform continuation of planar solutions with bounded endpoints. -/

namespace PlanarHgas

open Set Metric
open scoped NNReal

-- The two one-sided derivatives agree at the join since both equal V (z T).
private theorem append_solution {V : Plane → Plane} {z α : ℝ → Plane} {T S : ℝ}
    (hV : Continuous V) (hT : 0 ≤ T) (hS : T < S) (hz : Segment V z T)
    (hα : α T = z T)
    (hd : ∀ t ∈ Icc T S, HasDerivWithinAt α (V (α t)) (Icc T S) t) :
    ∃ w : ℝ → Plane, w 0 = z 0 ∧ Segment V w S := by
  let w (t : ℝ) := if t ≤ T then z t else α t
  have left (t : ℝ) (ht : t ≤ T) : w t = z t := if_pos ht
  have right (t : ℝ) (ht : T ≤ t) : w t = α t := by
    rcases ht.eq_or_lt with rfl | h
    · exact (left _ le_rfl).trans hα.symm
    · exact if_neg h.not_ge
  refine ⟨w, left 0 hT, ?_, ?_⟩
  · have h₁ : ContinuousOn w (Icc 0 T) := hz.1.congr (fun t ht => left t ht.2)
    have hc : ContinuousOn α (Icc T S) := HasDerivWithinAt.continuousOn hd
    have h₂ : ContinuousOn w (Icc T S) := hc.congr (fun t ht => right t ht.1)
    rw [← Icc_union_Icc_eq_Icc hT hS.le]
    exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
  · intro t ht
    rcases lt_trichotomy t T with h | rfl | h
    · rw [left t h.le]
      exact (hz.2 t ⟨ht.1, h⟩).congr_of_eventuallyEq
        ((gt_mem_nhds h).mono fun s hs => left s hs.le)
    · have dl : HasDerivWithinAt w (V (w t)) (Iic t) t := by
        rw [left t le_rfl]
        exact (hz.finish hV ⟨ht.1, le_rfl⟩).congr left (left t le_rfl)
      have dr : HasDerivWithinAt w (V (w t)) (Ici t) t := by
        rw [right t le_rfl]
        have d := hd t (left_mem_Icc.mpr hS.le)
        exact (d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hS)).congr right (right t le_rfl)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using dl.union dr
    · rw [right t h.le]
      exact ((hd t ⟨h.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds h ht.2)).congr_of_eventuallyEq
        ((lt_mem_nhds h).mono fun s hs => right s hs.le)

/-- A single positive time step works for every segment ending in the ball of radius B. -/
theorem uniform_extension {V : Plane → Plane} (hV : ContDiff ℝ 1 V) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : ℝ → Plane) (T : ℝ), 0 ≤ T → Segment V z T →
      ‖z T‖ ≤ B → ∃ w : ℝ → Plane, w 0 = z 0 ∧ Segment V w (T + δ) := by
  -- Bound the speed and the Lipschitz constant on a ball one unit larger.
  let r := B.toNNReal
  let a : ℝ≥0 := r + 1
  have hc := isCompact_closedBall (0 : Plane) (a : ℝ)
  obtain ⟨K, hK⟩ := hV.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hV.continuous.continuousOn
  let L := C.toNNReal
  have hb (p : Plane) (hp : p ∈ closedBall (0 : Plane) (a : ℝ)) : ‖V p‖ ≤ (L : ℝ) :=
    (hC p hp).trans (Real.le_coe_toNNReal C)
  let δ : ℝ := 1 / ((L : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro z T hT hz hB
  have hS : T < T + δ := lt_add_of_pos_right T hδ
  let t₀ : Icc T (T + δ) := ⟨T, left_mem_Icc.mpr hS.le⟩
  have hPL : IsPicardLindelof (fun _ => V) t₀ 0 a r L K := by
    apply IsPicardLindelof.of_time_independent hb hK
    dsimp only [t₀, a]
    rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le, NNReal.coe_add,
      NNReal.coe_one, add_sub_cancel_left]
    unfold δ
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  have hp : z T ∈ closedBall (0 : Plane) (r : ℝ) :=
    mem_closedBall_zero_iff.mpr (hB.trans (Real.le_coe_toNNReal B))
  obtain ⟨α, hα, hd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt hp
  exact append_solution hV.continuous hT hS hz hα hd

end PlanarHgas
