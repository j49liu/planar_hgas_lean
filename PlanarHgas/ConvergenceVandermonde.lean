import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.GCongr

/-! An elementary Vandermonde estimate for the separation in Proposition 6.5. -/

namespace PlanarHgas.Newton
open Matrix Finset

variable {n : ℕ}

private theorem det_bound (M : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (hb : ∀ i j, ‖M i j‖ ≤ b i) :
    ‖M.det‖ ≤ n.factorial * ∏ i, b i := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, b i := by
      refine sum_le_sum fun σ _ => ?_
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [norm_mul, hsign, one_mul, norm_prod, ← Equiv.prod_comp σ b]
      exact prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hb (σ i) i)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private theorem pow_diff {z w : ℂ} (hw : ‖w‖ ≤ ‖z‖) (k : Fin n) :
    ‖z ^ k.val - w ^ k.val‖ ≤ n * ‖z - w‖ * (max 1 ‖z‖) ^ n := by
  let R := max 1 ‖z‖
  have hr : 1 ≤ R := le_max_left _ _
  have hz : ‖z‖ ≤ R := le_max_right _ _
  rw [← geom_sum₂_mul, norm_mul, mul_right_comm (n : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range k.val, R ^ n := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [norm_mul, norm_pow, norm_pow]
      apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
        (pow_le_pow_left₀ (norm_nonneg _) (hw.trans hz) _) (by positivity) (by positivity)).trans
      rw [← pow_add]
      exact pow_le_pow_right₀ hr (by omega)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) (by positivity)

private theorem factorial_bound (n : ℕ) : n.factorial * n ≤ n ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    suffices (n + 1).factorial ≤ (n + 1) ^ n by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ this
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, pow_succ, mul_comm]
      exact Nat.mul_le_mul_right _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))

-- Subtract the row of the smaller root from that of the larger one.
private theorem det_gap_aux (v : Fin n → ℂ) {i j : Fin n} (hne : i ≠ j)
    (hle : ‖v j‖ ≤ ‖v i‖) : ‖(vandermonde v).det‖ ≤
      (n : ℝ) ^ n * ‖v i - v j‖ * (∏ l, max 1 ‖v l‖) ^ n := by
  let V := vandermonde v
  let M := V.updateRow i (V i + (-1 : ℂ) • V j)
  let b (l : Fin n) := (if i = l then (n : ℝ) * ‖v i - v j‖ else 1) * (max 1 ‖v l‖) ^ n
  have hb (l k : Fin n) : ‖M l k‖ ≤ b l := by
    by_cases he : i = l
    · subst l
      simpa [b, M, V, updateRow_self, vandermonde_apply, sub_eq_add_neg] using pow_diff hle k
    · simp only [b, if_neg he, one_mul, M, updateRow_ne (Ne.symm he), V, vandermonde_apply, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) k.isLt.le)
  have h := det_bound M b hb
  unfold M b at h
  rw [det_updateRow_add_smul_self V hne, prod_mul_distrib, Fintype.prod_ite_eq,
    prod_pow, ← mul_assoc, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast factorial_bound n) (norm_nonneg _)) (by positivity))

theorem det_gap (v : Fin n → ℂ) {i j : Fin n} (hne : i ≠ j) :
    ‖(vandermonde v).det‖ ≤ (n : ℝ) ^ n * ‖v i - v j‖ * (∏ l, max 1 ‖v l‖) ^ n := by
  rcases le_total ‖v j‖ ‖v i‖ with h | h
  · exact det_gap_aux v hne h
  · rw [norm_sub_rev]
    exact det_gap_aux v hne.symm h

theorem det_sq (v : Fin n → ℂ) :
    ‖(vandermonde v).det‖ ^ 2 =
      ∏ i, ∏ j, if i = j then 1 else ‖v i - v j‖ := by
  let f (i j : Fin n) := if i < j then ‖v j - v i‖ else 1
  have hd : ‖(vandermonde v).det‖ = ∏ i, ∏ j, f i j := by
    rw [det_vandermonde, norm_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [norm_prod, show Ioi i = univ.filter (i < ·) by ext; simp, prod_filter]
  rw [hd, sq]
  nth_rw 1 [prod_comm (f := f)]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [f, h, h.not_gt, h.ne, norm_sub_rev (v i)]
  · simp [h, f]
  · simp [f, h, h.not_gt, h.ne']

end PlanarHgas.Newton
