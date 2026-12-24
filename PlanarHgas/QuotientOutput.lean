import PlanarHgas.QuotientMatrix
import PlanarHgas.QuotientApprox

/-! Recover the imaginary part of the Newton approximant from a single
entry of the rational multiplication matrix in the Gaussian quotient. -/

namespace PlanarHgas.Newton

open Polynomial Module

noncomputable section

variable {D : ℤ[X]}

/-- Collect the two rows of rational coordinates into a polynomial over ℂ. -/
private def complexRepresentative (hn : 0 < D.natDegree) (x : GaussianQuotient D) : ℂ[X] :=
  let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
  ∑ v : Fin 2 × Fin D.natDegree,
    C ((b.repr x v : ℂ) * Complex.I ^ v.1.val) * X ^ v.2.val

private theorem representative_degree (hn : 0 < D.natDegree) (x : GaussianQuotient D) :
    (complexRepresentative hn x).natDegree < D.natDegree := by
  apply Nat.lt_of_le_pred
  · exact hn
  · unfold complexRepresentative
    apply natDegree_sum_le_of_forall_le
    exact fun v _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt v.2.isLt)

private theorem representative_top (hn : 0 < D.natDegree) (x : GaussianQuotient D) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    ((complexRepresentative hn x).coeff (D.natDegree - 1)).im =
      (b.repr x (1, ⟨D.natDegree - 1, by omega⟩) : ℝ) := by
  intro b
  let t : Fin D.natDegree := ⟨D.natDegree - 1, by omega⟩
  unfold complexRepresentative
  rw [finsetSum_coeff, Fintype.sum_prod_type]
  have hrow (i : Fin 2) :
      (∑ j : Fin D.natDegree,
        (C ((b.repr x (i,j) : ℂ) * Complex.I ^ i.val) * X ^ j.val).coeff
          (D.natDegree - 1)) = (b.repr x (i,t) : ℂ) * Complex.I ^ i.val := by
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow, if_neg (fun he => hj (Fin.ext he.symm))]
  rw [Fin.sum_univ_two]
  dsimp only
  rw [hrow, hrow]
  simp [t]

private theorem representative_eval (hn : 0 < D.natDegree) (x : GaussianQuotient D)
    (z : ℂ) (hz : (D.map (algebraMap ℤ gaussianRationals)).eval₂
      (algebraMap gaussianRationals ℂ) z = 0) :
    (complexRepresentative hn x).eval z =
      AdjoinRoot.lift (algebraMap gaussianRationals ℂ) z hz x := by
  let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
  conv_rhs => rw [← b.sum_repr x]
  unfold complexRepresentative
  rw [eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  unfold b
  rw [eval_mul, eval_C, eval_pow, eval_X, map_rat_smul, Rat.smul_def,
    gaussianBasis_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq,
    map_mul, AdjoinRoot.lift_of, map_pow, map_pow, AdjoinRoot.lift_root,
    show algebraMap gaussianRationals ℂ gaussianI = Complex.I from rfl, mul_assoc]

/-- The coordinate of i z^(n−1) is the imaginary part of the highest
coefficient. Multiplication by 1 reads it from the first matrix column. -/
private theorem representative_ell (hn : 0 < D.natDegree) (x : GaussianQuotient D) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    (ell (D.map (algebraMap ℤ ℂ)) (complexRepresentative hn x)).im =
      ((Algebra.leftMulMatrix b x (1, ⟨D.natDegree - 1, by omega⟩) (0, ⟨0, hn⟩) /
        (D.leadingCoeff : ℚ) : ℚ) : ℝ) := by
  intro b
  have hone : b (0, ⟨0, hn⟩) = 1 := by
    unfold b
    rw [gaussianBasis_apply]
    simp
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hd := (Polynomial.map_ne_zero_iff hi).mpr (ne_zero_of_natDegree_gt hn)
  have hdeg : (complexRepresentative hn x).degree < (D.map (algebraMap ℤ ℂ)).degree :=
    degree_lt_degree (by rw [natDegree_map_eq_of_injective hi]; exact representative_degree hn x)
  have hl : (D.map (algebraMap ℤ ℂ)).leadingCoeff = (D.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective hi D
  rw [ell, (Polynomial.mod_eq_self_iff hd).mpr hdeg, natDegree_map_eq_of_injective hi, hl,
    Complex.div_intCast_im, representative_top hn, Algebra.leftMulMatrix_eq_repr_mul,
    hone, mul_one, Rat.cast_div, Rat.cast_intCast]

private theorem gaussian_eval_integer (P : ℤ[X]) (z : ℂ) :
    (P.map (algebraMap ℤ gaussianRationals)).eval₂ (algebraMap gaussianRationals ℂ) z =
      (P.map (algebraMap ℤ ℂ)).eval z := by
  rw [← eval_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

theorem gaussian_roots_nonreal
    (hne : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (z : ℂ) (hz : (D.map (algebraMap ℤ gaussianRationals)).eval₂
      (algebraMap gaussianRationals ℂ) z = 0) : z.im ≠ 0 := by
  rw [gaussian_eval_integer] at hz
  intro h
  have he : (z.re : ℂ) = z := Complex.ext rfl h.symm
  apply Complex.ofReal_ne_zero.mpr (hne z.re)
  change Complex.ofRealHom ((D.map (algebraMap ℤ ℝ)).eval z.re) = 0
  rw [← eval_map_apply, Polynomial.map_map,
    RingHom.ext_int (Complex.ofRealHom.comp (algebraMap ℤ ℝ)) (algebraMap ℤ ℂ)]
  exact (congrArg (fun t => (D.map (algebraMap ℤ ℂ)).eval t) he).trans hz

private theorem representative_approxSum (hn : 0 < D.natDegree) (A : ℤ[X])
    (hd : (D.map (algebraMap ℤ ℂ)).Separable)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0) (k : ℕ) :
    let g := D.map (algebraMap ℤ gaussianRationals)
    let x := AdjoinRoot.mk g (A.map (algebraMap ℤ gaussianRationals)) *
      ((1 + quotientIterate g gaussianI k) * AdjoinRoot.of g (2 : gaussianRationals)⁻¹)
    approxSum (poles D) (residue A D) k =
      ell (D.map (algebraMap ℤ ℂ)) (complexRepresentative hn x) := by
  intro g x
  rw [ell_eq_sum hd, approxSum]
  refine Finset.sum_congr rfl ?_
  intro z hz
  have hz' : g.eval₂ (algebraMap gaussianRationals ℂ) z = 0 :=
    (gaussian_eval_integer D z).trans (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))
  have hit := (quotientIterate_spec (i := gaussianI) rfl (gaussian_roots_nonreal hne) k).2 z hz'
  rw [representative_eval hn x z hz']
  unfold x
  rw [map_mul, map_mul, map_add, map_one, hit, AdjoinRoot.lift_mk, gaussian_eval_integer,
    AdjoinRoot.lift_of, map_inv₀, map_ofNat]
  unfold residue
  ring

/-- The approximation used in the sign query is obtained by reading one
rational matrix entry and dividing by the leading coefficient of D. -/
theorem approxSum_im_matrix (hn : 0 < D.natDegree) (A : ℤ[X])
    (hd : (D.map (algebraMap ℤ ℂ)).Separable)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0) (k : ℕ) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    let x := AdjoinRoot.mk g (A.map (algebraMap ℤ gaussianRationals)) *
      ((1 + quotientIterate g gaussianI k) * AdjoinRoot.of g (2 : gaussianRationals)⁻¹)
    (approxSum (poles D) (residue A D) k).im =
      ((Algebra.leftMulMatrix b x (1, ⟨D.natDegree - 1, by omega⟩) (0, ⟨0, hn⟩) /
        (D.leadingCoeff : ℚ) : ℚ) : ℝ) := by
  intro b g x
  exact (congrArg Complex.im (representative_approxSum hn A hd hne k)).trans
    (representative_ell hn x)

end
end PlanarHgas.Newton
