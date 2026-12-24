import PlanarHgas.IntegralField
import PlanarHgas.RationalIntegral

/-! The direct homogeneous field of degree 2m+1 in Proposition 7.1. -/

namespace PlanarHgas

open Real MeasureTheory

noncomputable section

variable {ι : Type*} (s : Finset ι)

section AngularForm

variable (a : ι → ℝ)

def ssrQ (x y : ℝ) : ℝ := ∏ i ∈ s, (a i * x ^ 2 + y ^ 2)

theorem ssrQ_homogeneous (r x y : ℝ) :
    ssrQ s a (r * x) (r * y) = r ^ (2 * s.card) * ssrQ s a x y := by
  have hscale (i : ι) : a i * (r * x) ^ 2 + (r * y) ^ 2 =
      r ^ 2 * (a i * x ^ 2 + y ^ 2) := by ring
  simp only [ssrQ, hscale, Finset.prod_mul_distrib, Finset.prod_const, pow_mul]

theorem ssrQ_pos (ha : ∀ i ∈ s, 0 < a i) {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < ssrQ s a x y := by
  apply Finset.prod_pos
  intro i hi
  rcases h with hx | hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (ha i hi) (sq_pos_of_ne_zero hx)) (sq_nonneg y)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (ha i hi).le (sq_nonneg x)) (sq_pos_of_ne_zero hy)

private theorem ssrQ_smooth : ContDiff ℝ 1 (fun z : Plane => ssrQ s a z.1 z.2) := by
  unfold ssrQ
  fun_prop

end AngularForm

variable [DecidableEq ι] (b : ℝ) (c a : ι → ℝ)

def ssrP (x y : ℝ) : ℝ :=
  b * ssrQ s a x y + (x ^ 2 + y ^ 2) * ∑ i ∈ s, c i * a i * ssrQ (s.erase i) a x y

theorem ssrP_homogeneous (r x y : ℝ) :
    ssrP s b c a (r * x) (r * y) = r ^ (2 * s.card) * ssrP s b c a x y := by
  rw [ssrP, ssrP, ssrQ_homogeneous, mul_add (r ^ (2 * s.card))]
  congr 1
  · ring
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have he : 2 * s.card = 2 + 2 * (s.erase i).card := by
      have h := Finset.card_erase_add_one hi
      omega
    rw [ssrQ_homogeneous, he, pow_add]
    ring

private theorem ssrP_smooth : ContDiff ℝ 1 (fun z : Plane => ssrP s b c a z.1 z.2) := by
  unfold ssrP ssrQ
  fun_prop

def ssrX : Component := spinX (ssrP s b c a) (ssrQ s a)

def ssrY : Component := spinY (ssrP s b c a) (ssrQ s a)

theorem ssr_angular_pos (ha : ∀ i ∈ s, 0 < a i) (θ : ℝ) :
    0 < angular (ssrX s b c a) (ssrY s b c a) θ := by
  rw [ssrX, ssrY, spin_angular]
  apply ssrQ_pos s a ha
  by_cases h : cos θ = 0
  · exact Or.inr fun h' => by simpa [h, h'] using cos_sq_add_sin_sq θ
  · exact Or.inl h

/-- The first component takes value −1 at (0,1), so the scaling exponent is unique. -/
theorem ssr_direct_degree (d : ℕ) :
    (∀ r x y : ℝ, ssrX s b c a (r * x) (r * y) = r ^ d * ssrX s b c a x y ∧
      ssrY s b c a (r * x) (r * y) = r ^ d * ssrY s b c a x y) ↔ d = 2 * s.card + 1 := by
  have hx := spinX_homogeneous (ssrP_homogeneous s b c a) (ssrQ_homogeneous s a)
  have hy := spinY_homogeneous (ssrP_homogeneous s b c a) (ssrQ_homogeneous s a)
  constructor
  · intro h
    have hne : ssrX s b c a 0 1 ≠ 0 := by simp [ssrX, spinX, ssrQ]
    have he : (2 : ℝ) ^ d * ssrX s b c a 0 1 =
        2 ^ (2 * s.card + 1) * ssrX s b c a 0 1 := (h 2 0 1).1.symm.trans (hx 2 0 1)
    exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
      (mul_right_cancel₀ hne he)
  · rintro rfl r x y
    exact ⟨hx r x y, hy r x y⟩

/-- The chart of the direct field gives the same rational integral as Proposition 7.2.
The change of variables contributes the factor 1+t² in the denominator. -/
theorem ssr_direct (ha : ∀ i ∈ s, 0 < a i) :
    let P := ssrX s b c a
    let Q := ssrY s b c a
    let E := b + ∑ i ∈ s, c i * Real.sqrt (a i)
    (∀ θ, 0 < angular P Q θ) ∧ turnIntegral P Q = 2 * Real.pi * E ∧
      (GAS (field P Q) ↔ E < 0) := by
  let A (t : ℝ) := ssrNumerator s b c a t / (1 + t ^ 2)
  let D (t : ℝ) := ssrQ s a 1 t
  have hD (t : ℝ) : 0 < D t := ssrQ_pos s a ha (Or.inl one_ne_zero)
  have hu (t : ℝ) : ssrP s b c a 1 t = -(if 0 < D 0 then 1 else -1) * (1 + t ^ 2) * A t := by
    have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    unfold A
    rw [if_pos (hD 0), mul_assoc, mul_div_cancel₀ _ ht]
    simp [ssrNumerator, ssrP, ssrQ]
  have hrat (t : ℝ) : A t / D t = ssrNumerator s b c a t / ssrDenominator s a t := by
    simp [A, D, div_div, ssrQ, ssrDenominator]
  have hresult := spin_integral_sign (A := A) (D := D) (even_two_mul s.card)
    (ssrP_homogeneous s b c a) (ssrQ_homogeneous s a) (ssrP_smooth s b c a) (ssrQ_smooth s a)
    hu (fun _ => rfl) (ssrQ_pos s a ha (Or.inr one_ne_zero)).ne' (fun t => (hD t).ne')
  obtain ⟨_, _, hturn, hgas⟩ := hresult
  simp only [hrat] at hturn hgas
  refine ⟨ssr_angular_pos s b c a ha, ?_, hgas.trans (ssr_integral_sign s b c a ha).2⟩
  simp only [ssrQuotient s b c a ha] at hturn
  rw [integral_squareRootSum s b c a ha] at hturn
  exact hturn.trans (by ring)

end

end PlanarHgas
