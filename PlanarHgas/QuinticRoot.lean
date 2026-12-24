import PlanarHgas.QuinticDisk

/-! The integrable real part of the quintic kernel on the original disk. -/

namespace PlanarHgas.Quintic

open Polynomial MeasureTheory

noncomputable def kernel (t : ℝ) :=
  rootKernel (quinticRat.map (algebraMap ℚ ℂ)) (-13/10) (-1) t

theorem kernel_integral {α : ℝ} (h : quinticLabel.represents α) :
    Integrable (fun t => (kernel t).re) ∧
    (∫ t : ℝ, (kernel t).re) = Real.pi * (20 * α / 3) := by
  have hx : (quinticRat.map (algebraMap ℚ ℂ)).eval (α : ℂ) = 0 := by
    simpa [quinticRat, quinticLabel, quinticComplex] using (quintic_disk_root h).2.1
  have hpv : quinticRat.eval quinticLabel.right ≠ 0 := by norm_num [quinticRat, quinticLabel]
  have hv' : (quinticRat.map (algebraMap ℚ ℂ)).eval (↑(quinticLabel.right : ℝ) : ℂ) ≠ 0 := by
    norm_num [quinticRat, quinticLabel]
  obtain ⟨hne, hi⟩ := root_integral (Polynomial.map_ne_zero quintic_separable.ne_zero)
    quintic_separable.map hv' hx h.1.1 h.1.2 (quintic_other_roots h)
  unfold circlePoint at hne
  simp only [Complex.ofReal_ratCast] at hne
  obtain ⟨A, D, hd, ha, hn, he⟩ := mobius_polynomials quinticRat quinticLabel.left
    quinticLabel.right quintic_separable.ne_zero hpv hne
  have hgap : (A.map (algebraMap ℚ ℝ)).natDegree + 2 ≤ (D.map (algebraMap ℚ ℝ)).natDegree := by
    rw [natDegree_map, natDegree_map]
    omega
  have hint := (intsign_field (Or.inr hgap) (fun t => (hn t).ne')).2.1
  have eq (t : ℝ) : (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t =
      (rootKernel (quinticRat.map (algebraMap ℚ ℂ)) quinticLabel.left quinticLabel.right t).re := by
    simpa only [rootKernel, circlePoint, Complex.ofReal_ratCast] using he t
  simp_rw [eq] at hint
  have result := hi.realPart hint
  have hu : (quinticLabel.left : ℝ) = -13/10 := by norm_num [quinticLabel]
  have hv : (quinticLabel.right : ℝ) = -1 := by norm_num [quinticLabel]
  simp only [hu, hv, Complex.ofReal_re] at result hint
  exact ⟨hint, result.trans (by ring)⟩

end PlanarHgas.Quintic
