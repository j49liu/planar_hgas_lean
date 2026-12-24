import PlanarHgas.ResiduePolynomial
import PlanarHgas.IntegralDegree

/-! A common square-free integer polynomial for all labels of the reverse reduction. -/
namespace PlanarHgas.Newton
open Polynomial

private theorem squarefree_part {R : ℤ[X]} (hr : R ≠ 0) :
    ∃ B : ℤ[X], (B.map (algebraMap ℤ ℂ)).Separable ∧ B.natDegree ≤ R.natDegree ∧
      ∀ y : ℝ, (R.map (algebraMap ℤ ℝ)).eval y = 0 → (B.map (algebraMap ℤ ℝ)).eval y = 0 := by
  have ha : (0 : ℤ[X]).degree < R.degree := by
    rw [degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hr)
  obtain ⟨_,B,_,_,h⟩ := Hermite.reduce_integer hr ha
  have h' := h.extend ℝ
  refine ⟨B,(h.extend ℂ).separable,?_,?_⟩
  · have hi := FaithfulSMul.algebraMap_injective ℤ ℝ
    have hdvd : B.map (algebraMap ℤ ℝ) ∣ R.map (algebraMap ℤ ℝ) := by
      rw [h'.factor]
      exact dvd_mul_left _ _
    simpa only [natDegree_map_eq_of_injective hi] using
      natDegree_le_of_dvd hdvd ((Polynomial.map_ne_zero_iff hi).mpr hr)
  · intro y hy
    obtain ⟨k,hk⟩ := h'.cover
    have he := eval_eq_zero_of_dvd_of_eval_eq_zero hk hy
    rw [eval_pow] at he
    exact by_contra (fun hn => pow_ne_zero k hn he)

theorem imaginary_polynomial (A : ℤ[X]) {D : ℤ[X]} (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    ∃ B : ℤ[X], (B.map (algebraMap ℤ ℂ)).Separable ∧ B.natDegree ≤ D.natDegree ^ 2 ∧
      ∀ z ∈ poles D, (B.map (algebraMap ℤ ℝ)).eval (residue A D z).im = 0 := by
  have hd : D ≠ 0 := fun e => hs.ne_zero (by simp [e])
  obtain ⟨R,hR⟩ := differences_rational A D
  have hdeg : R.natDegree = D.natDegree ^ 2 := by
    rw [← natDegree_map (algebraMap ℚ ℂ), hR, differences_degree, poles_card hs]
  have hr : R ≠ 0 := by
    have hm : (differences A D).Monic := by
      apply monic_prod_of_monic
      intro z _
      apply monic_prod_of_monic
      exact fun w _ => monic_X_sub_C _
    exact fun e => hm.ne_zero (by rw [← hR,e, Polynomial.map_zero])
  obtain ⟨P,n,hn,hp,he⟩ := clear_positive R
  have hp0 : P ≠ 0 := by
    have h := mul_ne_zero (C_ne_zero.mpr (Int.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0))
      (Polynomial.map_ne_zero (f := algebraMap ℚ ℝ) hr)
    exact fun e => h (by rw [← he,e, Polynomial.map_zero])
  obtain ⟨B,hb,hle,hroot⟩ := squarefree_part hp0
  refine ⟨B,hb,hle.trans_eq (hp.trans hdeg), fun z hz => hroot _ ?_⟩
  have h := differences_root A hd hz
  rw [← hR, eval_map_algebraMap] at h
  change aeval (algebraMap ℝ ℂ (residue A D z).im) R = 0 at h
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective] at h
  rw [he,eval_mul,eval_map_algebraMap,h,mul_zero]

end PlanarHgas.Newton
