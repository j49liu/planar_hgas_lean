import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar Newton iteration for the sign of the real part, Section 6. -/

namespace PlanarHgas.Newton

noncomputable section

/-- The scalar recurrence. The nonvanishing theorem below justifies every inverse. -/
def iterate (x : ℂ) : ℕ → ℂ
  | 0 => x
  | k + 1 => (iterate x k + (iterate x k)⁻¹) / 2

def target (x : ℂ) : ℂ := Real.sign x.re

def ratio (x : ℂ) : ℂ := (x - target x) / (x + target x)

variable {x : ℂ}

private theorem target_norm (hx : x.re ≠ 0) : ‖target x‖ = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero _ hx with h | h <;> simp [target, h]

private theorem closer (hx : x.re ≠ 0) : ‖x - target x‖ < ‖x + target x‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, target, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.sign_mul_pos_of_ne_zero _ hx]

theorem initial_denominator_ne_zero (hx : x.re ≠ 0) : x + target x ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (closer hx))

theorem ratio_lt_one (hx : x.re ≠ 0) : ‖ratio x‖ < 1 := by
  rw [ratio, norm_div, div_lt_one (norm_pos_iff.mpr (initial_denominator_ne_zero hx))]
  exact closer hx

theorem power_lt_one (hx : x.re ≠ 0) (k : ℕ) : ‖ratio x ^ (2 ^ k : ℕ)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (ratio_lt_one hx) (by positivity)

private theorem one_sub_ne {E : ℂ} (hE : ‖E‖ < 1) : 1 - E ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hE
  exact lt_irrefl _ hE

private theorem one_add_ne {E : ℂ} (hE : ‖E‖ < 1) : 1 + E ≠ 0 := by
  rw [← sub_neg_eq_add]
  exact one_sub_ne (by rwa [norm_neg])

theorem denominator_ne_zero (hx : x.re ≠ 0) (k : ℕ) :
    1 - ratio x ^ (2 ^ k : ℕ) ≠ 0 :=
  one_sub_ne (power_lt_one hx k)

/-- In the coordinate E = (x−s)/(x+s), each step squares E. -/
theorem closed_form (hx : x.re ≠ 0) (k : ℕ) :
    iterate x k = target x * (1 + ratio x ^ (2 ^ k : ℕ)) / (1 - ratio x ^ (2 ^ k : ℕ)) := by
  induction k with
  | zero =>
    rw [iterate, pow_zero, pow_one, eq_div_iff (one_sub_ne (ratio_lt_one hx))]
    have hd := initial_denominator_ne_zero hx
    unfold ratio
    field_simp
    ring
  | succ k ih =>
    have hs : (target x)⁻¹ = target x := by rw [target, ← Complex.ofReal_inv, Real.inv_sign]
    have hm := denominator_ne_zero hx k
    have hp := one_add_ne (power_lt_one hx k)
    have hd := denominator_ne_zero hx (k + 1)
    rw [iterate, ih, eq_div_iff hd, pow_succ, pow_mul, mul_div_assoc, mul_inv, hs, inv_div]
    field_simp
    ring

theorem iterate_ne_zero (hx : x.re ≠ 0) (k : ℕ) : iterate x k ≠ 0 := by
  have hs : target x ≠ 0 := norm_pos_iff.mp (by rw [target_norm hx]; exact zero_lt_one)
  have hp := power_lt_one hx k
  rw [closed_form hx]
  exact div_ne_zero (mul_ne_zero hs (one_add_ne hp)) (one_sub_ne hp)

theorem error_identity (hx : x.re ≠ 0) (k : ℕ) :
    iterate x k - target x =
      2 * target x * ratio x ^ (2 ^ k : ℕ) / (1 - ratio x ^ (2 ^ k : ℕ)) := by
  rw [closed_form hx]
  have hd := denominator_ne_zero hx k
  field_simp
  ring

/-- Once the transformed error has norm at most 1/2, the inverse transform
amplifies its norm by at most a factor of four. -/
theorem error_le (hx : x.re ≠ 0) (k : ℕ) (hsmall : ‖ratio x‖ ^ (2 ^ k : ℕ) ≤ 1 / 2) :
    ‖iterate x k - target x‖ ≤ 4 * ‖ratio x‖ ^ (2 ^ k : ℕ) := by
  have hd : 1 / 2 ≤ ‖1 - ratio x ^ (2 ^ k : ℕ)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (ratio x ^ (2 ^ k : ℕ))
    rw [norm_one, norm_pow] at h
    linarith
  rw [error_identity hx, norm_div, norm_mul, norm_mul, Complex.norm_two, target_norm hx,
    norm_pow, div_le_iff₀ (by linarith : 0 < ‖1 - ratio x ^ (2 ^ k : ℕ)‖)]
  calc
    _ = 4 * ‖ratio x‖ ^ (2 ^ k : ℕ) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- At nonreal roots, the coordinate vector of Newton iterates is a unit in
the product algebra, with pointwise multiplication. -/
theorem evaluations_isUnit {ι : Type*} (ζ : ι → ℂ) (hζ : ∀ j, (ζ j).im ≠ 0) (k : ℕ) :
    IsUnit (fun j => iterate (-Complex.I * ζ j) k) := by
  apply Pi.isUnit_iff.mpr
  intro j
  apply isUnit_iff_ne_zero.mpr
  exact iterate_ne_zero (by simpa [neg_mul, Complex.I_mul_re] using hζ j) k

end

end PlanarHgas.Newton
