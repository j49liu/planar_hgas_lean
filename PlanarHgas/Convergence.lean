import PlanarHgas.Newton
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Log

/-! The scalar and aggregate error bounds of Proposition 6.5. -/

namespace PlanarHgas.Newton
open scoped ComplexConjugate

def sigma0 (n τ : ℕ) := n * (τ + 2 * Nat.clog 2 (n + 1))

def p1 (σ τ : ℕ) := σ + 2 * τ + 3

def p2 (n σ τ τ₁ : ℕ) := Nat.clog 2 n + τ₁ + (n - 1) * (τ + 2 + σ)

noncomputable def approxSum (s : Finset ℂ) (res : ℂ → ℂ) (k : ℕ) :=
  ∑ z ∈ s, res z * ((1 + iterate (-Complex.I * z) k) / 2)

noncomputable def upperSum (s : Finset ℂ) (res : ℂ → ℂ) :=
  ∑ z ∈ s with 0 < z.im, res z

variable {σ τ k : ℕ}

theorem size_bound (τ : ℕ) : 1 + (2 : ℝ) ^ τ + 1 ≤ 2 ^ (τ + 2) := by
  rw [pow_add]
  linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := τ)]

-- The difference of the two squared distances is exactly 4 |Re x|.
theorem contraction {x : ℂ} (hx : x.re ≠ 0)
    (hsep : 1 / (2 : ℝ) ^ σ ≤ 2 * |x.re|) (hsize : ‖x‖ ≤ 1 + (2 : ℝ) ^ τ) :
    ‖ratio x‖ ^ 2 ≤ 1 - 1 / (2 : ℝ) ^ p1 σ τ := by
  have ht : ‖target x‖ = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hx with h | h <;> simp [target, h]
  have heq : ‖x - target x‖ ^ 2 + 4 * |x.re| = ‖x + target x‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, target, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    rcases hx.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hden : ‖x + target x‖ ≤ (2 : ℝ) ^ (τ + 2) :=
    (norm_add_le _ _).trans ((add_le_add hsize ht.le).trans (size_bound τ))
  have hd := norm_pos_iff.mpr (initial_denominator_ne_zero hx)
  have hgap : 1 / (2 : ℝ) ^ p1 σ τ * ‖x + target x‖ ^ 2 ≤ 4 * |x.re| := by
    calc
      _ ≤ 1 / (2 : ℝ) ^ p1 σ τ * (2 ^ (τ + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hden 2) (by positivity)
      _ = 2 * (1 / (2 : ℝ) ^ σ) := by
        rw [p1, pow_add, pow_add, pow_add, Nat.mul_comm 2 τ, pow_mul]
        field_simp
      _ ≤ _ := by linarith only [hsep]
  rw [ratio, norm_div, div_pow, div_le_iff₀ (sq_pos_of_pos hd)]
  linarith only [heq, hgap]

-- Squaring the ratio at each step turns the gap into exponential decay
-- with exponent 2^(k-p-1).
private theorem ratio_power {r : ℝ} {p : ℕ} (hr : r ^ 2 ≤ 1 - 1 / (2 : ℝ) ^ p)
    (hk : p + 1 ≤ k) : r ^ (2 ^ k : ℕ) ≤ Real.exp (-(2 : ℝ) ^ (k - p - 1)) := by
  let j := k - p - 1
  have hpow : (2 : ℕ) ^ k = 2 * (2 ^ p * 2 ^ j) := by
    conv_lhs => rw [show k = 1 + (p + j) by unfold j; omega, pow_add, pow_one, pow_add]
  have hstep : r ^ 2 ≤ Real.exp (-(1 / (2 : ℝ) ^ p)) :=
    hr.trans (by linarith only [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ p))])
  rw [hpow, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg r) hstep _).trans
  rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply le_of_eq
  congr 1
  change (2 : ℝ) ^ p * 2 ^ j * -(1 / 2 ^ p) = -2 ^ j
  field_simp

theorem scalar_error {z : ℂ} (hn : z.im ≠ 0)
    (hsep : 1 / (2 : ℝ) ^ σ ≤ ‖z - conj z‖)
    (hsize : ‖z‖ ≤ 1 + (2 : ℝ) ^ τ) (hk : p1 σ τ + 2 ≤ k) :
    ‖iterate (-Complex.I * z) k - target (-Complex.I * z)‖ ≤
      4 * Real.exp (-(2 : ℝ) ^ (k - p1 σ τ - 1)) := by
  have hre : (-Complex.I * z).re = z.im := by simp [neg_mul]
  have hx : (-Complex.I * z).re ≠ 0 := by rwa [hre]
  have hc := contraction (σ := σ) (τ := τ) hx
    (by simpa [hre, Complex.sub_conj, norm_mul, abs_mul] using hsep)
    (by simpa [norm_mul] using hsize)
  have hpow := ratio_power hc (k := k) (by omega)
  have hsmall : Real.exp (-(2 : ℝ) ^ (k - p1 σ τ - 1)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hl := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k - p1 σ τ - 1)
    exact le_trans (by linarith only [hl]) (Real.add_one_le_exp ((2 : ℝ) ^ (k - p1 σ τ - 1)))
  exact (error_le hx k (hpow.trans hsmall)).trans (mul_le_mul_of_nonneg_left hpow (by norm_num))

variable {s : Finset ℂ} {res : ℂ → ℂ} {p B : ℕ}

theorem error_sum (hn : ∀ z ∈ s, z.im ≠ 0) (res : ℂ → ℂ) (k : ℕ) :
    approxSum s res k - upperSum s res =
      ∑ z ∈ s, res z * (iterate (-Complex.I * z) k - target (-Complex.I * z)) / 2 := by
  rw [approxSum, upperSum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hre : (-Complex.I * z).re = z.im := by simp [neg_mul]
  rw [target, hre]
  rcases (hn z hz).lt_or_gt with h | h
  · rw [Real.sign_of_neg h, if_neg h.not_gt, Complex.ofReal_neg, Complex.ofReal_one]; ring
  · rw [Real.sign_of_pos h, if_pos h, Complex.ofReal_one]; ring

/-- Proposition 6.5 for a finite set of nonreal poles with a known distance
from each conjugate and a uniform bound on the residues. -/
theorem convergence (hn : ∀ z ∈ s, z.im ≠ 0)
    (hsep : ∀ z ∈ s, 1 / (2 : ℝ) ^ σ ≤ ‖z - conj z‖)
    (hsize : ∀ z ∈ s, ‖z‖ ≤ 1 + (2 : ℝ) ^ τ)
    (hres : ∀ z ∈ s, ‖res z‖ ≤ (2 : ℝ) ^ p) (hk : p1 σ τ + 2 ≤ k) :
    ‖approxSum s res k - upperSum s res‖ ≤
      2 * s.card * (2 : ℝ) ^ p * Real.exp (-(2 : ℝ) ^ (k - p1 σ τ - 1)) := by
  let E := Real.exp (-(2 : ℝ) ^ (k - p1 σ τ - 1))
  rw [error_sum hn]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _z ∈ s, (2 : ℝ) ^ p * (4 * E) / 2 := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [norm_div, Complex.norm_two, norm_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul (hres z hz)
        (scalar_error (hn z hz) (hsep z hz) (hsize z hz) hk) (norm_nonneg _) (by positivity))
        (by norm_num)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; unfold E; ring

-- The dyadic precision argument uses exp(1) ≥ 2 once for each bit.
private theorem precision_bound {n j : ℕ} (hj : B + p + Nat.clog 2 (2 * n) ≤ 2 ^ j) :
    2 * n * (2 : ℝ) ^ p * Real.exp (-(2 : ℝ) ^ j) ≤ 1 / (2 : ℝ) ^ B := by
  have hn : 2 * (n : ℝ) ≤ 2 ^ Nat.clog 2 (2 * n) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2 * n)
  have he : (2 : ℝ) ^ (B + p + Nat.clog 2 (2 * n)) ≤ Real.exp ((2 : ℝ) ^ j) := by
    apply (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans
    rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
    exact_mod_cast hj
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  apply le_trans _ he
  rw [pow_add, pow_add]
  calc
    _ ≤ 2 ^ Nat.clog 2 (2 * n) * (2 : ℝ) ^ p * 2 ^ B := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity))
        (by positivity)
    _ = _ := by ring

/-- The iteration count from Proposition 6.5 suffices for B bits of accuracy. -/
theorem precision (hn : ∀ z ∈ s, z.im ≠ 0) (hs : 0 < s.card)
    (hsep : ∀ z ∈ s, 1 / (2 : ℝ) ^ σ ≤ ‖z - conj z‖)
    (hsize : ∀ z ∈ s, ‖z‖ ≤ 1 + (2 : ℝ) ^ τ)
    (hres : ∀ z ∈ s, ‖res z‖ ≤ (2 : ℝ) ^ p) (hB : 1 ≤ B)
    (hk : p1 σ τ + 1 + Nat.clog 2 (B + p + Nat.clog 2 (2 * s.card)) ≤ k) :
    ‖approxSum s res k - upperSum s res‖ ≤ 1 / (2 : ℝ) ^ B := by
  have hlog := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < 2 * s.card)
  have hcnt := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < B + p + Nat.clog 2 (2 * s.card))
  apply (convergence hn hsep hsize hres (k := k) (by omega)).trans
  exact precision_bound ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega))

end PlanarHgas.Newton
