import PlanarHgas.FactorResidue
import PlanarHgas.Chart

/-! The rotating branch of the GAS test using the factorisation certificate. -/

namespace PlanarHgas

open Polynomial Real

variable {d : ℕ} (a b : Fin (d + 1) → ℝ)

/-- Nonvanishing in the finite chart and at the omitted vertical direction
implies nonvanishing of the angular velocity on the full circle. -/
theorem angular_ne_zero_of_chart (hv : dense d a 0 1 ≠ 0)
    (hne : ∀ t : ℝ, (polyD d a b).eval t ≠ 0) :
    ∀ θ, angular (dense d a) (dense d b) θ ≠ 0 := by
  intro θ
  unfold angular
  by_cases hx : cos θ = 0
  · have hy : sin θ ≠ 0 := by
      intro hs
      have h := cos_sq_add_sin_sq θ
      simp [hx, hs] at h
    have hp := dense_homogeneous d a (sin θ) 0 1
    rw [mul_zero, mul_one] at hp
    rw [hx, zero_mul, hp, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hy (mul_ne_zero (pow_ne_zero _ hy) hv))
  · let t := sin θ / cos θ
    have hxy : cos θ * t = sin θ := mul_div_cancel₀ _ hx
    have he (p : Fin (d+1) → ℝ) :
        dense d p (cos θ) (sin θ) = cos θ ^ d * dense d p 1 t := by
      simpa only [mul_one, hxy] using dense_homogeneous d p (cos θ) 1 t
    have ht := hne t
    rw [polyD_eval] at ht
    rw [he a, he b]
    have hin : cos θ * (cos θ ^ d * dense d b 1 t) -
        sin θ * (cos θ ^ d * dense d a 1 t) =
        cos θ ^ (d+1) * (dense d b 1 t - t * dense d a 1 t) := by
      rw [← hxy]
      ring
    rw [hin]
    exact mul_ne_zero (pow_ne_zero _ hx) (right_ne_zero_of_mul ht)

/-- The equations and inequalities of the rotating certificate, including
the orientation test at the horizontal direction. -/
def RotationCertificate : Prop :=
  let A := polyA d a b
  let B := polyB d a b
  let D := polyD d a b
  let m := (d + 3) / 2
  dense d a 0 1 ≠ 0 ∧ ∃ U W : ℂ[X],
    U.Monic ∧ U.natDegree = m ∧ (∀ z ∈ U.roots, 0 < z.im) ∧ W.natDegree < m ∧
    D.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (U * coeffConj U) ∧
    A.map Complex.ofRealHom = C (D.leadingCoeff : ℂ) * (W * coeffConj U + coeffConj W * U) ∧
    0 < B.eval 0 * (W.coeff (m - 1)).im

private theorem orientation_sign {x y : ℝ} (hx : x ≠ 0) :
    0 < (if 0 < x then 1 else -1 : ℝ) * y ↔ 0 < x * y := by
  rcases hx.lt_or_gt with h | h
  · rw [if_neg h.not_gt, neg_one_mul, ← neg_mul_neg x y,
      mul_pos_iff_of_pos_left (neg_pos.mpr h)]
  · rw [if_pos h, one_mul, mul_pos_iff_of_pos_left h]

/-- The certificate alone characterises the rotating GAS case. No separate
nonvanishing hypothesis on the angular velocity is needed. -/
theorem rotating_gas_iff_factor (hd : Odd d) :
    ((∀ θ, angular (dense d a) (dense d b) θ ≠ 0) ∧ GAS (field (dense d a) (dense d b))) ↔
      RotationCertificate a b := by
  let m := (d + 3) / 2
  have hdim : d + 3 = 2 * m := by obtain ⟨k, hk⟩ := hd; unfold m; omega
  have ha : (polyA d a b).natDegree ≤ 2 * m - 2 := by
    have := polyA_natDegree_le d a b
    omega
  constructor
  · rintro ⟨hne, hgas⟩
    obtain ⟨hb, _, hdeg, _, hn, _⟩ := dense_tangent hd a b hne
    have hdeg' := hdeg.trans hdim
    obtain ⟨U, ⟨hu, hdu, hup, hD, ⟨W, ⟨hw, hA⟩, _⟩⟩, _⟩ :=
      factor_certificate (by omega) hdeg' ha hn
    refine ⟨vertical_ne_zero hne, U, W, hu, hdu, hup, hw, hD, hA, ?_⟩
    apply (orientation_sign hb).mp
    apply (factor_integral_sign hdeg' ha hu hdu hup hw hD hA _).mp
    exact (gas_iff_chart_integral hd a b hne).mp hgas
  · rintro ⟨hv, U, W, hu, hdu, hup, hw, hD, hA, hsign⟩
    have hdeg := (polyD_natDegree d a b hv).trans hdim
    have hl : (polyD d a b).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
    have hne := angular_ne_zero_of_chart a b hv (factor_no_real_zeros hl hu hup hD)
    have hb := (dense_tangent hd a b hne).1
    refine ⟨hne, (gas_iff_chart_integral hd a b hne).mpr ?_⟩
    apply (factor_integral_sign hdeg ha hu hdu hup hw hD hA _).mpr
    exact (orientation_sign hb).mpr hsign

theorem unit_coordinates {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, cos θ = x ∧ sin θ = y := by
  have hx : cos (arccos x) = x :=
    cos_arccos (by nlinarith [sq_nonneg (x + 1), sq_nonneg y])
      (by nlinarith [sq_nonneg (x - 1), sq_nonneg y])
  have hy : sin (arccos x) = |y| := by
    rw [sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, sqrt_sq_eq_abs]
  rcases le_total 0 y with hpos | hneg
  · exact ⟨arccos x, hx, hy.trans (abs_of_nonneg hpos)⟩
  · exact ⟨-arccos x, by rw [cos_neg, hx], by rw [sin_neg, hy, abs_of_nonpos hneg, neg_neg]⟩

/-- The odd-degree GAS criterion in terms of the two polynomial forms on
the unit circle and the rotating factorisation certificate. -/
theorem dense_gas_iff_factor (hd : Odd d) :
    let P := dense d a
    let Q := dense d b
    let K := fun x y => x * Q x y - y * P x y
    let H := fun x y => x * P x y + y * Q x y
    GAS (field P Q) ↔
      ((∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ K x y = 0) ∧
        ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → K x y = 0 → H x y < 0) ∨
      RotationCertificate a b := by
  intro P Q K H
  constructor
  · intro hg
    rcases (dense_gas_iff hd.pos a b).mp hg with ⟨⟨θ,hθ⟩, hneg⟩ | ⟨hne, _⟩
    · left
      refine ⟨⟨cos θ, sin θ, cos_sq_add_sin_sq θ, hθ⟩, ?_⟩
      intro x y hunit
      obtain ⟨t, rfl, rfl⟩ := unit_coordinates hunit
      exact hneg t
    · exact Or.inr ((rotating_gas_iff_factor a b hd).mp ⟨hne, hg⟩)
  · rintro (⟨⟨x,y,hunit,hk⟩, hneg⟩ | hcert)
    · obtain ⟨θ, rfl, rfl⟩ := unit_coordinates hunit
      exact (dense_gas_iff hd.pos a b).mpr (Or.inl
        ⟨⟨θ,hk⟩, fun t => hneg (cos t) (sin t) (cos_sq_add_sin_sq t)⟩)
    · exact ((rotating_gas_iff_factor a b hd).mpr hcert).2

end PlanarHgas
