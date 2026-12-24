import PlanarHgas.ConvergenceSeparation
import PlanarHgas.PolePrecisionLabel

/-! Bounds for the precision of pole approximations in terms of degrees
and integer coefficient sizes. -/

namespace PlanarHgas.PolePrecision
open Polynomial Newton
open scoped ComplexConjugate

variable {n u τ τ₁ : ℕ} {z w : ℂ} {P A D : ℤ[X]}

theorem represents_of_separable {β : ℝ} {c : ℚ}
    (hs : (P.map (algebraMap ℤ ℂ)).Separable)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ)^τ)
    (hr : (P.map (algebraMap ℤ ℝ)).eval β = 0)
    (he : |(c : ℝ)-β| < (1 / (2 : ℝ)^sigma0 P.natDegree τ)/4) :
    let η := 1 / (2 : ℚ)^sigma0 P.natDegree τ
    (RootLabel.mk P (c-η/2) (c+η/2)).represents β := by
  intro η
  have hmem (t : ℝ) (ht : (P.map (algebraMap ℤ ℝ)).eval t = 0) : (t : ℂ) ∈ poles P := by
    rw [poles, Multiset.mem_toFinset, mem_roots hs.ne_zero, IsRoot]
    have h := congrArg Complex.ofRealHom ht
    rw [← eval_map_apply, Polynomial.map_map,
      RingHom.ext_int (Complex.ofRealHom.comp (algebraMap ℤ ℝ)) (algebraMap ℤ ℂ),
      map_zero] at h
    exact h
  apply interval_represents hr _ (by simpa [η] using he)
  intro y hy hne
  have h := root_separation hs hc _ (hmem y hy) _ (hmem β hr) (Complex.ofReal_injective.ne hne)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  simpa [η] using h.le

/-- Label a specified root using the given square-free polynomial. -/
theorem label_of_root {B : ℤ[X]} {x : ℝ} (hs : (B.map (algebraMap ℤ ℂ)).Separable)
    (hx : (B.map (algebraMap ℤ ℝ)).eval x = 0) :
    ∃ l : RootLabel, l.poly = B ∧ l.represents x := by
  obtain ⟨τ,hc⟩ := coeff_bits B
  obtain ⟨c,h⟩ := exists_rat_near x (show 0 < (1 / (2 : ℝ)^sigma0 B.natDegree τ)/4 by positivity)
  rw [abs_sub_comm] at h
  exact ⟨_,rfl,represents_of_separable hs hc hx h⟩

end PlanarHgas.PolePrecision
