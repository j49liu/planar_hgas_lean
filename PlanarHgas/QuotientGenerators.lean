import PlanarHgas.QuotientMatrix

/-! Rational coordinates of the two generators of the Gaussian quotient.
The root acts by two companion matrices. Multiplication by −i exchanges
the real and imaginary coordinates and changes one sign. -/

namespace PlanarHgas.Newton
open Polynomial Module

noncomputable section

variable {D : ℤ[X]}

/-- The equation D(z) = 0 written in either of the two blocks of the
rational basis. This works for an arbitrary nonzero leading coefficient. -/
private theorem root_relation (hD : D ≠ 0) (j : Fin 2) :
    let z := AdjoinRoot.root (D.map (algebraMap ℤ gaussianRationals))
    let b := gaussianBasis hD
    (∑ t : Fin D.natDegree, (D.coeff t.val : ℚ) • b (j,t)) +
      (D.leadingCoeff : ℚ) • (gaussianI ^ j.val • z ^ D.natDegree) = 0 := by
  intro z b
  have he : aeval z (D.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, ← aeval_map_algebraMap gaussianRationals]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  rw [aeval_eq_sum_range, natDegree_map_eq_of_injective
    (FaithfulSMul.algebraMap_injective ℤ ℚ), Finset.sum_range_succ,
    ← Fin.sum_univ_eq_sum_range] at he
  simp only [coeff_map, coeff_natDegree, algebraMap_int_eq] at he
  have h := congrArg (fun x : GaussianQuotient D => gaussianI ^ j.val • x) he
  simp only [smul_add, Finset.smul_sum, smul_zero,
    smul_comm (gaussianI ^ j.val) (_ : ℚ)] at h
  simpa only [b, gaussianBasis_apply] using h

private theorem top_power_coord (hD : D ≠ 0) (j : Fin 2) (a : Fin 2 × Fin D.natDegree) :
    let z := AdjoinRoot.root (D.map (algebraMap ℤ gaussianRationals))
    let b := gaussianBasis hD
    b.repr (gaussianI ^ j.val • z ^ D.natDegree) a =
      if j = a.1 then -(D.coeff a.2.val : ℚ) / (D.leadingCoeff : ℚ) else 0 := by
  intro z b
  have hl : (D.leadingCoeff : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hD)
  have he := congrArg (b.coord a) (root_relation hD j)
  simp only [b, map_add, map_sum, map_smul, map_zero, Basis.coord_apply,
    Basis.repr_self_apply, smul_eq_mul] at he
  rw [Finset.sum_eq_single_of_mem a.2 (Finset.mem_univ _)] at he
  · obtain ⟨i,t⟩ := a
    by_cases hj : j = i
    · simp [hj] at he ⊢
      rw [eq_div_iff hl, mul_comm]
      exact eq_neg_of_add_eq_zero_right he
    · simp [hj,hl] at he ⊢
      exact he
  · intro t _ hne
    rw [if_neg (fun h => hne (congrArg Prod.snd h)), mul_zero]

/-- Each column shifts a basis vector one step, except that each block's
last column contains the coefficients obtained by solving D(z) = 0. -/
theorem gaussian_root_matrix (hn : 0 < D.natDegree) (a j : Fin 2 × Fin D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Algebra.leftMulMatrix b (AdjoinRoot.root g) a j =
      if j.1 = a.1 then
        if j.2.val + 1 = D.natDegree then -(D.coeff a.2.val : ℚ) / (D.leadingCoeff : ℚ)
        else if j.2.val + 1 = a.2.val then 1 else 0
      else 0 := by
  intro b g
  obtain ⟨i,t⟩ := j
  dsimp only
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have he : AdjoinRoot.root g * b (i,t) =
      gaussianI ^ i.val • AdjoinRoot.root g ^ (t.val + 1) := by
    unfold b
    rw [gaussianBasis_apply, mul_smul_comm, pow_succ']
  rw [he]
  rcases (Nat.succ_le_of_lt t.isLt).eq_or_lt with h | h
  · change t.val + 1 = D.natDegree at h
    rw [if_pos h, h]
    exact top_power_coord (ne_zero_of_natDegree_gt hn) i a
  · let u : Fin D.natDegree := ⟨t.val + 1,h⟩
    rw [if_neg h.ne, show gaussianI ^ i.val • AdjoinRoot.root g ^ (t.val + 1) =
      b (i,u) from (gaussianBasis_apply _ i u).symm, Basis.repr_self_apply]
    obtain ⟨k,r⟩ := a
    by_cases hik : i = k <;> simp [hik, Fin.ext_iff, u]

theorem gaussian_root_entry (hn : 0 < D.natDegree) (a j : Fin 2 × Fin D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    let x := Algebra.leftMulMatrix b (AdjoinRoot.root g) a j
    x = 0 ∨ x = 1 ∨ ∃ t : Fin D.natDegree, x = -(D.coeff t.val : ℚ) / (D.leadingCoeff : ℚ) := by
  dsimp only
  rw [gaussian_root_matrix hn]
  split
  · split
    · exact Or.inr (Or.inr ⟨a.2,rfl⟩)
    · split <;> simp
  · exact Or.inl rfl

private theorem gaussianI_sq : gaussianI ^ 2 = -1 := by
  apply Subtype.ext
  change Complex.I ^ 2 = -1
  exact Complex.I_sq

/-- The action of −i on each pair of coordinates is (x,y) ↦ (y,−x). -/
theorem gaussian_negI_matrix (hn : 0 < D.natDegree) (a j : Fin 2 × Fin D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Algebra.leftMulMatrix b (AdjoinRoot.of g (-gaussianI)) a j =
      if j.1 = 0 then (if (1,j.2) = a then -1 else 0)
      else (if (0,j.2) = a then 1 else 0) := by
  intro b g
  obtain ⟨i,t⟩ := j
  dsimp only
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have h : (-gaussianI) • b (0,t) = -b (1,t) := by
      simp [b, gaussianBasis_apply]
    rw [h, map_neg, Finsupp.neg_apply, Basis.repr_self_apply]
    by_cases he : (1,t) = a <;> simp [he]
  · have h : (-gaussianI) • b (1,t) = b (0,t) := by
      unfold b
      rw [gaussianBasis_apply, gaussianBasis_apply, smul_smul]
      simp [← sq, gaussianI_sq]
    rw [h, Basis.repr_self_apply]
    simp

theorem gaussian_negI_entry (hn : 0 < D.natDegree) (a j : Fin 2 × Fin D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    let x := Algebra.leftMulMatrix b (AdjoinRoot.of g (-gaussianI)) a j
    x = 0 ∨ x = 1 ∨ x = -1 := by
  dsimp only
  rw [gaussian_negI_matrix hn]
  split <;> split <;> simp

end
end PlanarHgas.Newton
