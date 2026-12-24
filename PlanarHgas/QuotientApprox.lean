import PlanarHgas.QuotientGaussian
import PlanarHgas.ConvergencePolynomial

/-! Relate the quotient-algebra calculation to the approximation in
Proposition 6.5 and to the rational input of the final sign comparison. -/

namespace PlanarHgas.Newton

open Polynomial

private theorem nonreal_of_no_real_roots {D : ℤ[X]}
    (h : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (z : ℂ) (hz : (D.map (algebraMap ℤ ℂ)).eval z = 0) : z.im ≠ 0 := by
  intro hi
  have he : (z.re : ℂ) = z := Complex.ext rfl hi.symm
  apply Complex.ofReal_ne_zero.mpr (h z.re)
  change Complex.ofRealHom ((D.map (algebraMap ℤ ℝ)).eval z.re) = 0
  rw [← eval_map_apply, Polynomial.map_map,
    RingHom.ext_int (Complex.ofRealHom.comp (algebraMap ℤ ℝ)) (algebraMap ℤ ℂ)]
  exact (congrArg (fun t => (D.map (algebraMap ℤ ℂ)).eval t) he).trans hz

theorem approxSum_eq_ellClass (A : ℤ[X]) {D : ℤ[X]}
    (h : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0) (k : ℕ) :
    let d := D.map (algebraMap ℤ ℂ)
    approxSum (poles D) (residue A D) k = ellClass d
      (AdjoinRoot.mk d (A.map (algebraMap ℤ ℂ)) *
        ((1 + quotientIterate d Complex.I k) * AdjoinRoot.of d (2 : ℂ)⁻¹)) :=
  (ellClass_newton _ (nonreal_of_no_real_roots h) k).symm

private theorem gaussian_components {z : ℂ} (hz : z ∈ gaussianRationals) :
    ∃ a b : ℚ, z.re = a ∧ z.im = b := by
  unfold gaussianRationals at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem z h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨0, 1, by simp, by simp⟩
  | algebraMap a => exact ⟨a, 0, by simp, by simp⟩
  | add z w _ _ h₁ h₂ =>
    obtain ⟨a,b,ha,hb⟩ := h₁
    obtain ⟨c,d,hc,hd⟩ := h₂
    exact ⟨a+c, b+d, by simp [ha, hc], by simp [hb, hd]⟩
  | inv z _ h =>
    obtain ⟨a,b,ha,hb⟩ := h
    refine ⟨a/(a*a+b*b), -b/(a*a+b*b), ?_, ?_⟩ <;>
      simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ha, hb]
  | mul z w _ _ h₁ h₂ =>
    obtain ⟨a,b,ha,hb⟩ := h₁
    obtain ⟨c,d,hc,hd⟩ := h₂
    exact ⟨a*c-b*d, a*d+b*c, by simp [ha, hb, hc, hd], by simp [ha, hb, hc, hd]⟩

/-- The imaginary part used in the sign test is a quotient of integers. -/
theorem approxSum_im_fraction (A : ℤ[X]) {D : ℤ[X]}
    (hd : (D.map (algebraMap ℤ ℂ)).Separable)
    (h : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0) (k : ℕ) :
    ∃ N M : ℤ, M ≠ 0 ∧ (approxSum (poles D) (residue A D) k).im = (N : ℝ) / M := by
  have hg : approxSum (poles D) (residue A D) k ∈ gaussianRationals := by
    rw [approxSum_eq_ellClass A h k]
    exact ellClass_newton_gaussian A hd (nonreal_of_no_real_roots h) k
  obtain ⟨_, b, _, hb⟩ := gaussian_components hg
  exact ⟨b.num, b.den, by exact_mod_cast b.den_ne_zero, by rw [hb, Rat.cast_def]; simp⟩

end PlanarHgas.Newton
