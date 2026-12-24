import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The precision estimate for the reverse reduction in Theorem 7.6. -/

namespace PlanarHgas.PolePrecision

open Polynomial

noncomputable section

def beta (A D : ℂ[X]) (z : ℂ) := (A.eval z / D.derivative.eval z).im

/-- The four strict upper bounds on ε in Section 7. -/
def threshold (σ : ℕ) (M δ η : ℝ) :=
  min 1 (min (1 / 2 ^ (σ + 2)) (min (δ / (2 * M)) (η * δ ^ 2 / (16 * M ^ 2))))

variable {M δ ε η : ℝ} {z w : ℂ}

/-- If M ≤ 2ᵇ, δ = 2⁻ᵈ and η = 2⁻ˢ, this many fractional bits suffice
for the strict precision inequalities. -/
theorem dyadic_threshold (σ d s b : ℕ) (hm : 1 ≤ M) (hb : M ≤ 2 ^ b) :
    1 / (2 : ℝ)^(σ+s+2*d+2*b+5) <
      threshold σ M (1 / 2^d) (1 / 2^s) := by
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have bound (l : ℕ) (hl : l < σ+s+2*d+2*b+5) :
      (2 : ℝ)^l < 2^(σ+s+2*d+2*b+5) := pow_lt_pow_right₀ (by norm_num) hl
  simp only [threshold, lt_min_iff]
  refine ⟨(div_lt_one (by positivity)).mpr (by simpa using bound 0 (by omega)),
    one_div_lt_one_div_of_lt (by positivity) (bound _ (by omega)), ?_, ?_⟩
  · have h := bound (d+1+b) (by omega)
    rw [pow_add, pow_succ] at h
    field_simp
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt h
  · have h := bound (s+2*d+4+2*b) (by omega)
    rw [pow_add, pow_add, pow_add, mul_comm 2 d, mul_comm 2 b, pow_mul, pow_mul] at h
    rw [mul_comm d 2, mul_comm b 2] at h
    norm_num at h
    have hsq := pow_le_pow_left₀ hm'.le hb 2
    field_simp
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_lt h

private theorem eval_change {r : ℝ} {P : ℂ[X]}
    (hp : ∀ t : ℂ, ‖t‖ ≤ r → ‖P.derivative.eval t‖ ≤ M)
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖P.eval w - P.eval z‖ ≤ M * ‖w-z‖ := by
  apply (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (P.hasDerivAt t).hasDerivWithinAt)
  · exact fun t ht => hp t (by simpa using ht)
  · simpa using hz
  · simpa using hw

-- Split the perturbation into the change of the numerator and the change
-- of the reciprocal denominator. The denominator at w is at least δ/2.
private theorem quotient_change {a b d e : ℂ}
    (hm : 1 ≤ M) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε)
    (ha : ‖a‖ ≤ M) (hD : δ ≤ ‖d‖) (hE : δ/2 ≤ ‖e‖)
    (hnum : ‖b-a‖ ≤ M * ε) (hden : ‖e-d‖ ≤ M * ε) :
    ‖b/e - a/d‖ ≤ 4 * M^2 * ε / δ^2 := by
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have hd0 := norm_pos_iff.mp (hd.trans_le hD)
  have he0 := norm_pos_iff.mp ((half_pos hd).trans_le hE)
  have hsplit : b/e - a/d = (b-a)/e - a*(e-d)/(e*d) := by field_simp; ring
  rw [hsplit]
  apply (norm_sub_le _ _).trans
  rw [norm_div, norm_div, norm_mul, norm_mul]
  calc
    _ ≤ M*ε / (δ/2) + M*(M*ε)/((δ/2)*δ) := by
      exact add_le_add (div_le_div₀ (by positivity) hnum (half_pos hd) hE)
        (div_le_div₀ (by positivity) (mul_le_mul ha hden (norm_nonneg _) hm'.le)
          (by positivity) (mul_le_mul hE hD hd.le (norm_nonneg _)))
    _ = 2*M*ε/δ + 2*M^2*ε/δ^2 := by ring
    _ ≤ _ := by
      field_simp
      nlinarith only [hm, hd']

private theorem same_sign {x y : ℝ} (h : |y-x| < |x|) :
    (0 < y ↔ 0 < x) ∧ (y < 0 ↔ x < 0) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    constructor <;> constructor <;> intro <;> linarith
  · rw [abs_of_nonpos hx] at h
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    constructor <;> constructor <;> intro <;> linarith

/-- Error in the imaginary part of a simple-pole residue. The input
δ may be taken to be 2^(-σ(n-1)). The estimates also certify the
half-plane and a nonzero approximate denominator. -/
theorem estimate {A D : ℂ[X]} {σ τ : ℕ}
    (hm : 1 ≤ M) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hz : ‖z‖ ≤ 1 + (2 : ℝ)^τ) (hi : 1 / (2 : ℝ)^(σ+1) ≤ |z.im|)
    (hD : δ ≤ ‖D.derivative.eval z‖)
    (hM : ∀ t : ℂ, ‖t‖ ≤ 2 + (2 : ℝ)^τ →
      ‖A.eval t‖ ≤ M ∧ ‖A.derivative.eval t‖ ≤ M ∧ ‖D.derivative.derivative.eval t‖ ≤ M)
    (he : ε < threshold σ M δ η) (hw : ‖w-z‖ < ε) :
    (0 < w.im ↔ 0 < z.im) ∧ (w.im < 0 ↔ z.im < 0) ∧
      δ/2 ≤ ‖D.derivative.eval w‖ ∧
      |beta A D w - beta A D z| ≤ 4 * M^2 * ε / δ^2 ∧
      4 * M^2 * ε / δ^2 < η/4 := by
  simp only [threshold, lt_min_iff] at he
  obtain ⟨he₁, he₂, he₃, he₄⟩ := he
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have he0 := (norm_nonneg _).trans_lt hw
  have him : |w.im-z.im| < |z.im| := by
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans_lt (hw.trans (he₂.trans_le (le_trans ?_ hi)))
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hz' : ‖z‖ ≤ 2 + (2 : ℝ)^τ := by linarith
  have hw' : ‖w‖ ≤ 2 + (2 : ℝ)^τ := by linarith [norm_le_norm_sub_add w z]
  have hn := (eval_change (P := A) (fun t h => (hM t h).2.1) hz' hw').trans
    (mul_le_mul_of_nonneg_left hw.le hm'.le)
  have hdif := (eval_change (P := D.derivative) (fun t h => (hM t h).2.2) hz' hw').trans
    (mul_le_mul_of_nonneg_left hw.le hm'.le)
  have hwD : δ/2 ≤ ‖D.derivative.eval w‖ := by
    rw [lt_div_iff₀ (by positivity)] at he₃
    have h := norm_sub_norm_le (D.derivative.eval z) (D.derivative.eval w)
    rw [norm_sub_rev] at h
    linarith only [h, hD, hdif, he₃]
  refine ⟨(same_sign him).1, (same_sign him).2, hwD, ?_, ?_⟩
  · unfold beta
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans
      (quotient_change hm hd hd' he0 (hM z hz').1 hD hwD hn hdif)
  · rw [lt_div_iff₀ (by positivity)] at he₄
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [he₄]

end

end PlanarHgas.PolePrecision
