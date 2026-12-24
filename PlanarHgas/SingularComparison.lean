import PlanarHgas.RootComparisons
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Singular-value sums from the positive roots of det(t² I − MᵀM).
Repeated singular values are recorded by the multiplicities of these roots. -/

namespace PlanarHgas.SingularComparison

open Polynomial
open scoped Matrix
noncomputable section

variable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ)

def poly : ℤ[X] := (Mᵀ * M).charpoly.comp (X^2)

def mat := M.map (algebraMap ℤ ℝ)

def sv (i : Fin n) : ℝ := (mat M).toEuclideanLin.singularValues i

theorem degree : (poly M).natDegree = n * 2 := by
  rw [poly, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_X_pow]

theorem monic : (poly M).Monic :=
  (Matrix.charpoly_monic _).comp (monic_X.pow 2) (by simp)

theorem eval_det (t : ℝ) :
    ((poly M).map (algebraMap ℤ ℝ)).eval t =
      (Matrix.scalar _ (t^2) - (mat M)ᵀ * mat M).det := by
  rw [poly, Polynomial.map_comp, ← Matrix.charpoly_map, Matrix.map_mul, Matrix.transpose_map,
    Polynomial.map_pow, map_X, eval_comp, eval_pow, eval_X, Matrix.eval_charpoly]
  rfl

theorem nonneg (i : Fin n) : 0 ≤ sv M i :=
  (mat M).toEuclideanLin.singularValues_nonneg _

private theorem gram_charpoly :
    ((Mᵀ*M).charpoly.map (algebraMap ℤ ℝ)) = ∏ i, (X - C ((sv M i)^2)) := by
  let T := (mat M).toEuclideanLin
  have he : (Mᵀ*M).charpoly.map (algebraMap ℤ ℝ) = (T.adjoint ∘ₗ T).charpoly := by
    rw [← Matrix.charpoly_map, Matrix.map_mul, Matrix.transpose_map]
    change ((mat M)ᵀ * mat M).charpoly = _
    unfold T
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      ← Matrix.toLin_mul, Matrix.charpoly_toLin]
  rw [he, T.isSymmetric_adjoint_comp_self.charpoly_eq finrank_euclideanSpace_fin]
  apply Finset.prod_congr rfl
  intro i _
  change X - C (T.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace_fin i) =
    X - C ((T.singularValues i)^2)
  rw [T.sq_singularValues_fin finrank_euclideanSpace_fin]

theorem factor :
    (poly M).map (algebraMap ℤ ℝ) =
      (∏ i, (X - C (sv M i))) * ∏ i, (X - C (-sv M i)) := by
  rw [poly, Polynomial.map_comp, gram_charpoly, Polynomial.map_pow, map_X, prod_comp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_comp, X_comp, C_comp, map_pow, map_neg, sub_neg_eq_add, sq_sub_sq, mul_comm]

theorem roots :
    ((poly M).map (algebraMap ℤ ℝ)).roots =
    Finset.univ.val.map (sv M) + Finset.univ.val.map (fun i => -sv M i) := by
  have hn (f : Fin n → ℝ) : (∏ i, (X - C (f i))) ≠ 0 := by
    simp [Finset.prod_ne_zero_iff, X_sub_C_ne_zero]
  rw [factor, roots_mul (mul_ne_zero (hn _) (hn _)), roots_prod _ _ (hn _), roots_prod _ _ (hn _)]
  simp

def positives : Finset ℝ :=
  ((poly M).map (algebraMap ℤ ℝ)).roots.toFinset.filter (0 < ·)

theorem pos_count : (positives M).card ≤ n := by
  have hs : positives M ⊆ Finset.univ.image (sv M) := by
    intro x h
    rw [positives, roots, Finset.mem_filter, Multiset.mem_toFinset,
      Multiset.mem_add] at h
    rcases h with ⟨h | h, hx⟩
    · exact Finset.mem_image.mpr (Multiset.mem_map.mp h)
    · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
      exact False.elim ((neg_nonpos.mpr (nonneg M i)).not_gt hx)
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

def multiplicity (x : ℝ) : ℕ := ((poly M).map (algebraMap ℤ ℝ)).rootMultiplicity x

theorem sum_pos :
    (∑ x ∈ positives M, (multiplicity M x : ℝ)*x) = ∑ i, sv M i := by
  let posPart := fun x : ℝ => if 0 < x then x else 0
  let p := (poly M).map (algebraMap ℤ ℝ)
  have he : (∑ x ∈ positives M, (multiplicity M x : ℝ)*x) = (p.roots.map posPart).sum := by
    rw [positives, Finset.sum_filter, Finset.sum_multiset_map_count]
    simp only [multiplicity, p, posPart, count_roots, nsmul_eq_mul, mul_ite, mul_zero]
  have h₁ : (posPart ∘ sv M) = sv M := by
    funext i
    simp only [Function.comp_apply, posPart]
    split
    · rfl
    · exact le_antisymm (nonneg M i) (not_lt.mp (by assumption))
  have h₂ : (posPart ∘ fun i => -sv M i) = fun _ => (0:ℝ) := by
    funext i
    exact if_neg (neg_nonpos.mpr (nonneg M i)).not_gt
  rw [he, show p.roots = _ from roots M, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    h₁, h₂, Multiset.sum_add, ← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum]
  simp


/-- One label per distinct positive singular value, with its multiplicity as
coefficient. The empty sum covers zero matrices and empty dimensions. -/
theorem algsum (b : ℚ) :
    ∃ (s : AlgSum) (e : Fin s.count ≃ ↥(positives M)),
      s.offset = -b ∧
      (∀ i, (s.labels i).poly = poly M ∧ (s.labels i).represents (e i) ∧
        s.weights i = (multiplicity M (e i) : ℚ)) ∧
      s.degreeBound ≤ 2 + n*(2*(n*2)+4) ∧
      s.hasValue ((∑ i, sv M i) - b) ∧ (s.accepts ↔ (∑ i, sv M i) < b) := by
  let e := (Fintype.equivFin ↥(positives M)).symm
  have h (i) : ((poly M).map (algebraMap ℤ ℝ)).eval (e i).val = 0 := by
    apply (mem_roots ((monic M).map _).ne_zero).mp
    exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp (e i).property).1
  choose l hl using fun i => label_with_polynomial (monic M).ne_zero (h i)
  let s : AlgSum := ⟨_, -b, fun i => multiplicity M (e i), l⟩
  have hv : s.hasValue ((∑ i, sv M i) - b) := by
    refine ⟨fun i => e i,fun i => (hl i).2,?_⟩
    simp only [s, Rat.cast_neg, Rat.cast_natCast]
    rw [← sum_pos M, sub_eq_neg_add]
    congr 1
    let f (x : ℝ) := (multiplicity M x : ℝ)*x
    exact ((e.sum_comp fun x => f x.val).trans (Finset.sum_coe_sort (positives M) f)).symm
  refine ⟨s,e,rfl,fun i => ⟨(hl i).1,(hl i).2,rfl⟩,?_,hv,?_⟩
  · simp only [AlgSum.degreeBound,s,fun i => (hl i).1,degree,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (pos_count M)) _
  · rw [AlgSum.accepts_iff hv, sub_neg]

theorem field_comparison (b : ℚ) :
    ∃ (d : ℕ) (_ : Odd d) (_ : d ≤ 2 + n*(2*(n*2)+4) + 1) (u v : Fin (d+1) → ℤ),
      let P := dense d (fun i => (u i : ℝ))
      let Q := dense d (fun i => (v i : ℝ))
      (∀ θ, angular P Q θ ≠ 0) ∧
      turnIntegral P Q = 2 * Real.pi * ((∑ i, sv M i) - b) ∧
      (GAS (field P Q) ↔ (∑ i, sv M i) < b) ∧
      (Lyapunov (field P Q) ↔ (∑ i, sv M i) ≤ b) ∧
      (Centre (field P Q) ↔ (∑ i, sv M i) = b) := by
  obtain ⟨s,_,_,_,hd,hv,hs⟩ := algsum M b
  obtain ⟨d,hdo,hle,u,v,hr,hi,hg,hl,hc⟩ := algsum_to_bounded_field hv
  exact ⟨d,hdo,hle.trans (Nat.add_le_add_right hd _),u,v,hr,hi,hg.trans hs,
    hl.trans sub_nonpos,hc.trans sub_eq_zero⟩

end
end PlanarHgas.SingularComparison
