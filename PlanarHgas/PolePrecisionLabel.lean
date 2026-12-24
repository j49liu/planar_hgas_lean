import PlanarHgas.PolePrecision
import PlanarHgas.Labels

/-! Rational endpoints for the residue labels in the reverse reduction. -/

namespace PlanarHgas.PolePrecision

open Polynomial Set

noncomputable section

/-- Coordinates in ℚ specify a Gaussian rational. -/
def RationalPair (w : ℂ) : Prop := ∃ a b : ℚ, w.re = a ∧ w.im = b

variable {w z : ℂ}

theorem exists_approx (z : ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℂ, RationalPair w ∧ ‖w-z‖ < ε := by
  obtain ⟨a, ha⟩ := exists_rat_near z.re (half_pos he)
  obtain ⟨b, hb⟩ := exists_rat_near z.im (half_pos he)
  refine ⟨⟨a,b⟩, ⟨a,b,rfl,rfl⟩, ?_⟩
  rw [norm_sub_rev]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

private theorem RationalPair.add (hz : RationalPair z) (hw : RationalPair w) :
    RationalPair (z+w) := by
  obtain ⟨a,b,ha,hb⟩ := hz
  obtain ⟨c,d,hc,hd⟩ := hw
  exact ⟨a+c,b+d,by simp [ha,hc],by simp [hb,hd]⟩

private theorem RationalPair.mul (hz : RationalPair z) (hw : RationalPair w) :
    RationalPair (z*w) := by
  obtain ⟨a,b,ha,hb⟩ := hz
  obtain ⟨c,d,hc,hd⟩ := hw
  refine ⟨a*c-b*d,a*d+b*c,?_,?_⟩ <;> simp [ha,hb,hc,hd]

private theorem RationalPair.inv (hw : RationalPair w) : RationalPair w⁻¹ := by
  obtain ⟨a,b,ha,hb⟩ := hw
  refine ⟨a/(a*a+b*b),-b/(a*a+b*b),?_,?_⟩ <;>
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, ha,hb]

private theorem eval_rat (P : ℤ[X]) (hw : RationalPair w) :
    RationalPair ((P.map (algebraMap ℤ ℂ)).eval w) := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨a, 0, by simp, by simp⟩
  | add p q hp hq =>
    rw [Polynomial.map_add, eval_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, eval_mul, Polynomial.map_X, eval_X]
    exact ih.mul hw

theorem beta_rat (A D : ℤ[X]) (hw : RationalPair w) :
    ∃ c : ℚ, beta (A.map (algebraMap ℤ ℂ)) (D.map (algebraMap ℤ ℂ)) w = c := by
  unfold beta
  rw [derivative_map, div_eq_mul_inv]
  obtain ⟨_,c,_,h⟩ := (eval_rat A hw).mul (eval_rat D.derivative hw).inv
  exact ⟨c,h⟩

/-- The quarter-gap error margin excludes all other roots even from
the closed interval with radius half the separation bound. -/
theorem interval_represents {p : ℤ[X]} {β : ℝ} {c η : ℚ}
    (hβ : (p.map (algebraMap ℤ ℝ)).eval β = 0)
    (hsep : ∀ y : ℝ, (p.map (algebraMap ℤ ℝ)).eval y = 0 → y ≠ β → (η : ℝ) ≤ |y-β|)
    (herr : |(c : ℝ)-β| < (η : ℝ)/4) :
    (RootLabel.mk p (c-η/2) (c+η/2)).represents β := by
  obtain ⟨hl,hu⟩ := abs_lt.mp herr
  have hinside : β ∈ Ioo ((c:ℝ)-(η:ℝ)/2) ((c:ℝ)+(η:ℝ)/2) := by
    constructor <;> linarith
  have hsmall (y : ℝ) (hy : y ∈ Icc ((c:ℝ)-(η:ℝ)/2) ((c:ℝ)+(η:ℝ)/2))
      (hy0 : (p.map (algebraMap ℤ ℝ)).eval y = 0) : y = β := by
    by_contra hne
    apply (hsep y hy0 hne).not_gt
    rw [abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  unfold RootLabel.represents
  dsimp only
  push_cast
  have hle := (hinside.1.trans hinside.2).le
  exact ⟨hinside, fun h => hinside.1.ne (hsmall _ (left_mem_Icc.mpr hle) h),
    fun h => hinside.2.ne' (hsmall _ (right_mem_Icc.mpr hle) h), hβ,
    fun y hy => hsmall y (Ioo_subset_Icc_self hy)⟩

end

end PlanarHgas.PolePrecision
