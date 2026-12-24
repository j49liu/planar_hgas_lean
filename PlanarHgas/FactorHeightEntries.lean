import PlanarHgas.FactorHeightSquarefree

/-! Bounds for each entry of the integer system in Hermite reduction. -/

namespace PlanarHgas.FactorHeight

open Polynomial Finset

variable {A G B : ℤ[X]} {n m b c τ : ℕ}

private structure Bound (F : ℤ[X]) (n b : ℕ) : Prop where
  deg : F.natDegree ≤ n
  coeff : ∀ i, |F.coeff i| ≤ (2 : ℤ) ^ b

private theorem Bound.mul (h : Bound A n b) (g : Bound G m c) :
    Bound (A * G) (n + m) (n + m + (b + c)) := by
  have hd : (A * G).natDegree ≤ n + m := natDegree_mul_le.trans (Nat.add_le_add h.deg g.deg)
  refine ⟨hd, fun i => ?_⟩
  by_cases hi : n + m < i
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi), abs_zero]
    positivity
  rw [coeff_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ ((2 : ℤ) ^ (b + c)) ?_).trans
  · rw [Nat.card_antidiagonal, nsmul_eq_mul, pow_add _ (n + m)]
    have hh : i + 1 ≤ 2 ^ (n + m) := Nat.lt_of_le_of_lt (le_of_not_gt hi) Nat.lt_two_pow_self
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  · intro j _
    rw [abs_mul, pow_add]
    exact mul_le_mul (h.coeff _) (g.coeff _) (abs_nonneg _) (by positivity)

private theorem Bound.deriv (h : Bound A n b) : Bound A.derivative n (b + n) := by
  refine ⟨(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans h.deg), fun i => ?_⟩
  rw [coeff_derivative]
  by_cases hi : n < i + 1
  · rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt hi), zero_mul, abs_zero]
    positivity
  have hh : i + 1 ≤ 2 ^ n := (le_of_not_gt hi).trans Nat.lt_two_pow_self.le
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℤ) + 1), pow_add]
  exact mul_le_mul (h.coeff _) (by exact_mod_cast hh) (by positivity) (by positivity)

private theorem Bound.sub (h : Bound A n b) (g : Bound G n b) :
    Bound (A - G) n (b + 1) := by
  refine ⟨(natDegree_sub_le A G).trans (max_le h.deg g.deg), fun i => ?_⟩
  rw [coeff_sub, pow_succ, mul_two]
  exact (abs_sub _ _).trans (add_le_add (h.coeff _) (g.coeff _))

private theorem monomial_bound {i : ℕ} (hi : i ≤ n) : Bound (X ^ i) n 0 := by
  refine ⟨by rwa [natDegree_X_pow], fun j => ?_⟩
  rw [coeff_X_pow]
  split <;> norm_num

/-- One column for each coefficient of P or R in
A G = (P' G − P G') B + R G². -/
noncomputable def column (G B : ℤ[X]) : Fin G.natDegree ⊕ Fin B.natDegree → ℤ[X]
  | .inl i => ((X ^ i.val).derivative * G - X ^ i.val * G.derivative) * B
  | .inr i => X ^ i.val * G ^ 2

def entryBits (n τ : ℕ) := 2 * τ + 10 * n + 1

def minorBits (n τ : ℕ) := (n + entryBits n τ) * n

def reducedBits (n τ : ℕ) := minorBits n τ + (τ + 2 * n)

theorem column_bits (hg : G.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (cg : ∀ i, |G.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * n))
    (cb : ∀ i, |B.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * n))
    (k : ℕ) (i : Fin G.natDegree ⊕ Fin B.natDegree) :
    |(column G B i).coeff k| ≤ (2 : ℤ) ^ entryBits n τ := by
  have g : Bound G n (τ + 2 * n) := ⟨hg, cg⟩
  have t : Bound B n (τ + 2 * n) := ⟨hb, cb⟩
  cases i with
  | inl i =>
    have x := monomial_bound (i.isLt.le.trans hg)
    have d := x.deriv.mul g
    rw [show n + n + (0 + n + (τ + 2 * n)) = n + n + (0 + (τ + 2 * n + n)) by omega] at d
    apply (((d.sub (x.mul g.deriv)).mul t).coeff k).trans
    exact pow_le_pow_right₀ (by decide) (by unfold entryBits; omega)
  | inr i =>
    rw [column, sq]
    apply (((monomial_bound (i.isLt.le.trans hb)).mul (g.mul g)).coeff k).trans
    exact pow_le_pow_right₀ (by decide) (by unfold entryBits; omega)

theorem rhs_bits (ha : A.natDegree ≤ n) (hg : G.natDegree ≤ n)
    (ca : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ)
    (cg : ∀ i, |G.coeff i| ≤ (2 : ℤ) ^ (τ + 2 * n)) (k : ℕ) :
    |(A * G).coeff k| ≤ (2 : ℤ) ^ entryBits n τ := by
  have a : Bound A n τ := ⟨ha, ca⟩
  have g : Bound G n (τ + 2 * n) := ⟨hg, cg⟩
  exact ((a.mul g).coeff k).trans (pow_le_pow_right₀ (by decide) (by unfold entryBits; omega))

end PlanarHgas.FactorHeight
