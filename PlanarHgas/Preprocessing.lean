import PlanarHgas.Chart
import PlanarHgas.FixedDegree

/-! Algebraic tests for the invariant directions and the signed integral
in the rotating case. No bound on the cost of real root isolation is used. -/
namespace PlanarHgas
open Real

variable {P Q : Component} {d : ℕ}

private theorem representatives (hd : Odd d)
    (hp : ∀ r x y : ℝ, P (r*x) (r*y) = r ^ d * P x y)
    (hq : ∀ r x y : ℝ, Q (r*x) (r*y) = r ^ d * Q x y)
    (θ : ℝ) :
    ∃ u > (0 : ℝ), (angular P Q θ = u * (-P 0 1) ∧ radial P Q θ = u * Q 0 1) ∨
      ∃ t, angular P Q θ = u * chartB P Q t ∧ radial P Q θ = u * chartA P Q t := by
  let x := cos θ
  let y := sin θ
  change ∃ u > (0 : ℝ), (x * Q x y - y * P x y = u * (-P 0 1) ∧
    x * P x y + y * Q x y = u * Q 0 1) ∨
    ∃ t, x * Q x y - y * P x y = u * chartB P Q t ∧ x * P x y + y * Q x y = u * chartA P Q t
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro h
      have hh : x ^ 2 + y ^ 2 = 1 := cos_sq_add_sin_sq θ
      simp [hx,h] at hh
    refine ⟨_, hd.add_one.pow_pos hy, Or.inl ?_⟩
    have p : P 0 y = y ^ d * P 0 1 := by simpa using hp y 0 1
    have q : Q 0 y = y ^ d * Q 0 1 := by simpa using hq y 0 1
    rw [hx, p, q, pow_succ]
    constructor <;> ring
  · refine ⟨_, hd.add_one.pow_pos hx, Or.inr ⟨y/x, ?_⟩⟩
    have p := hp x 1 (y/x)
    have q := hq x 1 (y/x)
    rw [mul_one, mul_div_cancel₀ _ hx] at p q
    rw [p, q, pow_succ, chartB, chartA]
    constructor <;> field_simp

/-- The chart for invariant rays requires a separate check at the vertical
direction. This also works if the angular polynomial vanishes identically. -/
theorem ray_chart (hd : Odd d)
    (hp : ∀ r x y : ℝ, P (r*x) (r*y) = r ^ d * P x y)
    (hq : ∀ r x y : ℝ, Q (r*x) (r*y) = r ^ d * Q x y) :
    ((∃ θ, angular P Q θ = 0) ↔ (P 0 1 = 0 ∨ ∃ t, chartB P Q t = 0)) ∧
    ((∀ θ, angular P Q θ = 0 → radial P Q θ < 0) ↔
      ((P 0 1 = 0 → Q 0 1 < 0) ∧ ∀ t, chartB P Q t = 0 → chartA P Q t < 0)) := by
  constructor
  · constructor
    · rintro ⟨θ,h⟩
      obtain ⟨u,hu,hrep⟩ := representatives hd hp hq θ
      rcases hrep with ⟨he, _⟩ | ⟨t,he,_⟩
      · exact Or.inl (neg_eq_zero.mp ((mul_eq_zero.mp (he.symm.trans h)).resolve_left hu.ne'))
      · exact Or.inr ⟨t, (mul_eq_zero.mp (he.symm.trans h)).resolve_left hu.ne'⟩
    · rintro (h | ⟨t,h⟩)
      · exact ⟨π / 2, by simp [angular, h]⟩
      · exact ⟨arctan t, by rw [(chart_rates hp hq t).2,h,mul_zero]⟩
  · constructor
    · intro h
      constructor
      · intro h0
        simpa [radial] using h (π / 2) (by simp [angular, h0])
      · intro t ht
        obtain ⟨hr,ha⟩ := chart_rates hp hq t
        have hh := h (arctan t) (by rw [ha,ht,mul_zero])
        rw [hr] at hh
        exact neg_of_mul_neg_right hh (hd.add_one.pow_nonneg _)
    · rintro ⟨h0,h₁⟩ θ h
      obtain ⟨u,hu,hrep⟩ := representatives hd hp hq θ
      rcases hrep with ⟨he,hr⟩ | ⟨t,he,hr⟩
      · rw [hr]
        exact mul_neg_of_pos_of_neg hu (h0
          (neg_eq_zero.mp ((mul_eq_zero.mp (he.symm.trans h)).resolve_left hu.ne')))
      · rw [hr]
        exact mul_neg_of_pos_of_neg hu (h₁ t ((mul_eq_zero.mp (he.symm.trans h)).resolve_left hu.ne'))

/-- The arithmetic test for dense coefficient lists. In the rotating case
dense_tangent proves the denominator has no real roots and the integral
converges absolutely. -/
def arithmeticTest (d : ℕ) (a b : Fin (d+1) → ℝ) : Prop :=
  let A := polyA d a b
  let B := polyB d a b
  let D := polyD d a b
  let σ : ℝ := if 0 < B.eval 0 then 1 else -1
  let ray := dense d a 0 1 = 0 ∨ ∃ t, B.eval t = 0
  Odd d ∧
    ((ray ∧ (dense d a 0 1 = 0 → dense d b 0 1 < 0) ∧ ∀ t, B.eval t = 0 → A.eval t < 0) ∨
    (¬ ray ∧ 0 < ∫ t : ℝ, (-σ * A.eval t) / D.eval t))

/-- Correctness of the case distinction from Lemma 6.1 and Theorem 7.6.
This result refers to mathematical predicates, with no time bound. -/
theorem dense_gas_iff_arithmetic {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ) :
    GAS (field (dense d a) (dense d b)) ↔ arithmeticTest d a b := by
  by_cases odd : Odd d
  · obtain ⟨hz,hs⟩ := ray_chart odd (dense_homogeneous d a) (dense_homogeneous d b)
    simp only [arithmeticTest, and_iff_right odd, polyA_eval, polyB_eval]
    unfold chartA chartB at hs
    unfold chartB at hz
    by_cases hr : ∃ θ, angular (dense d a) (dense d b) θ = 0
    · have hn : ¬ (∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :=
        fun h => not_exists.mpr h hr
      have H := dense_gas_iff hd a b
      dsimp only at H
      rw [H, or_iff_left (fun h => hn h.1), and_iff_right hr, hs,
        or_iff_left (fun h => h.1 (hz.mp hr)), and_iff_right (hz.mp hr)]
    · have H := gas_iff_chart_integral odd a b (not_exists.mp hr)
      simp only [polyA_eval, polyB_eval] at H
      have hn := mt hz.mpr hr
      rw [or_iff_right (fun h => hn h.1), and_iff_right hn]
      exact H
  · have he := d.even_or_odd.resolve_right odd
    exact iff_of_false (dense_even_not_gas hd he a b) (fun h => odd h.1)

end PlanarHgas
