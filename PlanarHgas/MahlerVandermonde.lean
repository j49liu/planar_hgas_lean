import PlanarHgas.ConvergenceVandermonde
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# The Vandermonde estimate in Mahler's separation theorem

Gram–Schmidt gives Hadamard's determinant bound over the complex numbers.
After subtracting one row from another we retain the exponent of each
monomial in the difference bound. The sum of their squares is strictly
less than n³/3, which yields the strict inequality in Lemma 2.3(iv).
-/

namespace PlanarHgas.FactorHeight
open Matrix Finset Module InnerProductSpace
variable {n : ℕ}

theorem hadamard_sq (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.det‖ ^ 2 ≤ ∏ i, ∑ j, ‖M i j‖ ^ 2 := by
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (M i)
  let a := EuclideanSpace.basisFun (Fin n) ℂ
  have hdim : finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis hdim f
  have ha : a.toBasis.toMatrix f = Mᵀ := by
    ext i j
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  have hd : M.det = a.toBasis.det b * b.toBasis.det f := by
    rw [Basis.det_apply, Basis.det_apply, ← det_mul, ← OrthonormalBasis.coe_toBasis b,
      Basis.toMatrix_mul_toMatrix, ha, det_transpose]
  have hb : b.toBasis.det f = ∏ i, inner ℂ (b i) (f i) :=
    gramSchmidtOrthonormalBasis_det hdim f
  rw [hd, norm_mul, a.det_to_matrix_orthonormalBasis b, one_mul, hb, norm_prod, ← prod_pow]
  refine prod_le_prod (fun _ _ => sq_nonneg _) fun i _ => ?_
  have hi := norm_inner_le_norm (𝕜 := ℂ) (b i) (f i)
  rw [b.orthonormal.1 i, one_mul] at hi
  exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq (EuclideanSpace.norm_sq_eq (f i))

private theorem sum_sq_lt (hn : 0 < n) :
    3 * ∑ i : Fin n, (i.val : ℝ) ^ 2 < (n : ℝ)^3 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)^2)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ (m+1)]
    nlinarith [show 0 ≤ ((m+1 : ℕ) : ℝ) by positivity]

private theorem pow_diff {z w : ℂ} (hw : ‖w‖ ≤ ‖z‖) (k : Fin n) :
    ‖z ^ k.val - w ^ k.val‖ ≤ k.val * ‖z - w‖ * (max 1 ‖z‖) ^ (n-1) := by
  let R := max 1 ‖z‖
  have hr : 1 ≤ R := le_max_left _ _
  have hz : ‖z‖ ≤ R := le_max_right _ _
  rw [← geom_sum₂_mul, norm_mul, mul_right_comm (k.val : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range k.val, R ^ (n-1) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [norm_mul, norm_pow, norm_pow]
      apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
        (pow_le_pow_left₀ (norm_nonneg _) (hw.trans hz) _) (by positivity) (by positivity)).trans
      rw [← pow_add]
      exact pow_le_pow_right₀ hr (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem det_gap_aux (v : Fin n → ℂ) {i j : Fin n} (hne : i ≠ j)
    (hval : v i ≠ v j) (hle : ‖v j‖ ≤ ‖v i‖) :
    3 * ‖(vandermonde v).det‖ ^ 2 <
      (n : ℝ) ^ (n+2) * ‖v i - v j‖ ^ 2 * ((∏ l, max 1 ‖v l‖) ^ (n-1)) ^ 2 := by
  let V := vandermonde v
  let M := V.updateRow i (V i + (-1 : ℂ) • V j)
  let S := ∑ k : Fin n, (k.val : ℝ) ^ 2
  let R (l : Fin n) := max 1 ‖v l‖
  let B (l : Fin n) := if i = l then S * ‖v i - v j‖ ^ 2 else (n : ℝ)
  have row (l : Fin n) : ∑ k, ‖M l k‖ ^ 2 ≤ B l * (R l ^ (n-1)) ^ 2 := by
    by_cases he : i = l
    · subst l
      unfold B S
      rw [if_pos rfl, sum_mul, sum_mul]
      refine sum_le_sum fun k _ => ?_
      rw [← mul_pow, ← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [M, V, R, updateRow_self, vandermonde_apply, sub_eq_add_neg] using pow_diff hle k
    · unfold B
      rw [if_neg he]
      apply le_trans _ (show (∑ _k : Fin n, (R l ^ (n-1)) ^ 2) ≤
        (n : ℝ) * (R l ^ (n-1)) ^ 2 by simp [nsmul_eq_mul])
      refine sum_le_sum fun k _ => ?_
      simp only [M, updateRow_ne (Ne.symm he), V, vandermonde_apply, norm_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  have hp : ∏ l, B l = S * ‖v i - v j‖ ^ 2 * (n : ℝ) ^ (n-1) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have hrest : (∏ l ∈ univ.erase i, B l) = ∏ _l ∈ univ.erase i, (n : ℝ) := by
      exact prod_congr rfl fun l hl => if_neg (mem_erase.mp hl).1.symm
    rw [hrest,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    simp [B]
  have h := (hadamard_sq M).trans
    (prod_le_prod (fun l _ => sum_nonneg fun _ _ => sq_nonneg _) (fun l _ => row l))
  unfold M at h
  rw [det_updateRow_add_smul_self V hne, prod_mul_distrib, hp, prod_pow, prod_pow] at h
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hδ := norm_pos_iff.mpr (sub_ne_zero.mpr hval)
  have hR : 0 < ∏ l, R l := prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3))
  calc
    _ = (3*S) * (‖v i - v j‖ ^ 2 * (n : ℝ) ^ (n-1) * ((∏ l, R l) ^ (n-1)) ^ 2) := by ring
    _ < (n : ℝ)^3 * (‖v i - v j‖ ^ 2 * (n : ℝ) ^ (n-1) * ((∏ l, R l) ^ (n-1)) ^ 2) :=
      mul_lt_mul_of_pos_right (sum_sq_lt hn) (by positivity)
    _ = _ := by
      rw [show n+2 = 3+(n-1) by omega, pow_add]
      unfold R
      ring

theorem vandermonde_gap (v : Fin n → ℂ) {i j : Fin n} (hval : v i ≠ v j) :
    3 * ‖(vandermonde v).det‖ ^ 2 <
      (n : ℝ) ^ (n+2) * ‖v i - v j‖ ^ 2 * ((∏ l, max 1 ‖v l‖) ^ (n-1)) ^ 2 := by
  have hne : i ≠ j := fun he => hval (congrArg v he)
  rcases le_total ‖v j‖ ‖v i‖ with h | h
  · exact det_gap_aux v hne hval h
  · rw [norm_sub_rev]
    exact det_gap_aux v hne.symm hval.symm h

end PlanarHgas.FactorHeight
