import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Local bounds on angular sectors and the first exit from an open set. -/

namespace PlanarHgas

open Set Filter Topology

/-- A local upper bound by a multiple of the absolute angular rate at every
angle yields a single bound on the whole circle. -/
theorem periodic_bound {R Ω : ℝ → ℝ}
    (pR : Function.Periodic R (2 * Real.pi)) (pΩ : Function.Periodic Ω (2 * Real.pi))
    (h : ∀ a : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 a, R x ≤ C * |Ω x|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, R x ≤ C * |Ω x| := by
  let U (C : ℝ) := interior {x | 0 ≤ C ∧ R x ≤ C * |Ω x|}
  have hmono : Monotone U := by
    intro A B hab
    apply interior_mono
    intro x hx
    exact ⟨hx.1.trans hab, hx.2.trans (mul_le_mul_of_nonneg_right hab (abs_nonneg _))⟩
  have cover : Icc 0 (2 * Real.pi) ⊆ ⋃ C, U C := by
    intro a _
    obtain ⟨C, hC, ha⟩ := h a
    exact mem_iUnion.mpr ⟨C, mem_interior_iff_mem_nhds.mpr (ha.mono fun _ hx => ⟨hC, hx⟩)⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.elim_directed_cover U (fun _ => isOpen_interior)
    cover hmono.directed_le
  have bound : Icc 0 (2 * Real.pi) ⊆ {x | 0 ≤ C ∧ R x ≤ C * |Ω x|} :=
    hC.trans interior_subset
  refine ⟨C, (bound (left_mem_Icc.mpr Real.two_pi_pos.le)).1, fun x => ?_⟩
  have periodic : Function.Periodic (fun x => R x ≤ C * |Ω x|) (2 * Real.pi) := by
    intro y
    simp only [pR y, pΩ y]
  obtain ⟨y, hy, he⟩ := periodic.exists_mem_Ico₀ Real.two_pi_pos x
  exact he.mpr (bound (Ico_subset_Icc_self hy)).2

/-- A continuous path that starts in an open set and ends outside it has a
positive first exit time. -/
theorem first_exit {f : ℝ → ℝ} {T : ℝ} {s : Set ℝ}
    (hT : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T)) (ho : IsOpen s)
    (h0 : f 0 ∈ s) (hbad : f T ∉ s) :
    ∃ t ∈ Ioc 0 T, f t ∉ s ∧ ∀ u ∈ Ico 0 t, f u ∈ s := by
  have hk : IsCompact (Icc 0 T ∩ f ⁻¹' sᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc ho.isClosed_compl) inter_subset_left
  obtain ⟨t, ⟨⟨ht, htT⟩, hout⟩, hmin⟩ :=
    hk.exists_isLeast ⟨T, right_mem_Icc.mpr hT, hbad⟩
  have hpos := ht.lt_of_ne (fun he => hout (show f t ∈ s by rw [← he]; exact h0))
  refine ⟨t, ⟨hpos, htT⟩, hout, ?_⟩
  intro u hu
  by_contra h
  exact hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans htT⟩, h⟩)

end PlanarHgas
