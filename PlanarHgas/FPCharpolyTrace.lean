import PlanarHgas.FPReverseVieta
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! A trace formula counting every eigenvalue with algebraic multiplicity.
It follows by factoring a scalar polynomial before evaluating it at the matrix. -/
namespace PlanarHgas.BitModel.Char
open Polynomial Matrix DenseRat
variable {n : ℕ} {σ : Type} [Fintype σ]
variable {M : Matrix (Fin n) (Fin n) ℂ} {f : σ → ℂ}

theorem spectrum_card (hf : M.charpoly = ∏ i, (X - C (f i))) :
    n = Fintype.card σ := by
  have h := congrArg natDegree hf
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)] at h
  simpa using h

private theorem det_eval (hf : M.charpoly = ∏ i, (X - C (f i))) (P : ℂ[X]) :
    (aeval M P).det = ∏ i, P.eval (f i) := by
  have hs := IsAlgClosed.splits P
  induction hs using Submonoid.closure_induction with
  | one => simp
  | mul p q _ _ hp hq => rw [map_mul,det_mul,hp,hq]; simp [Finset.prod_mul_distrib]
  | mem p hp =>
    rcases hp with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [aeval_C]
      change (Matrix.scalar _ a).det = _
      simp [scalar_apply,det_diagonal,spectrum_card hf]
    · rw [map_add,aeval_X,aeval_C]
      change (M + Matrix.scalar _ a).det = _
      rw [show M + Matrix.scalar _ a = -(Matrix.scalar _ (-a) - M) by
          rw [map_neg,neg_sub,sub_neg_eq_add],
        Matrix.det_neg,← eval_charpoly,hf,eval_prod]
      have hh : (-1 : ℂ)^Fintype.card (Fin n) = ∏ _ : σ, (-1:ℂ) := by
        simp [spectrum_card hf]
      rw [hh,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp [add_comm]

theorem trace_power (hf : M.charpoly = ∏ i, (X - C (f i))) (k : ℕ) :
    (M^k).trace = ∑ i, f i ^ k := by
  have hc : (M^k).charpoly = ∏ i, (X - C (f i ^ k)) := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly,eval_prod]
    have ht := det_eval hf (C t - X ^ k)
    rw [map_sub,aeval_C,map_pow,aeval_X] at ht
    simpa only [eval_sub,eval_pow,eval_X,eval_C] using ht
  rw [Matrix.trace_eq_sum_roots_charpoly,hc,Finset.prod_eq_multiset_prod,
    Finset.sum_eq_multiset_sum]
  have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i => f i ^ k))
  rw [Multiset.map_map] at h
  exact congrArg Multiset.sum h

theorem factorization (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (m : ℕ) (f : Fin m → ℂ), M.charpoly = ∏ i, (X - C (f i)) := by
  let l := M.charpoly.roots.toList
  refine ⟨l.length,l.get,?_⟩
  have hr : Finset.univ.val.map l.get = M.charpoly.roots := by
    rw [Fin.univ_val_map,List.ofFn_get]
    exact Multiset.coe_toList _
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic M.charpoly_monic,
    ← hr,Multiset.map_map,Finset.prod_eq_multiset_prod]
  rfl

def powerTrace (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : ℚ := (A^k).trace

theorem vieta_charpoly (A : Matrix (Fin n) (Fin n) ℤ) :
    (poly (vietaList (powerTrace A) n)).map (algebraMap ℝ ℂ) =
      A.charpoly.map (algebraMap ℤ ℂ) := by
  let M := A.map (algebraMap ℤ ℂ)
  obtain ⟨m,f,hf⟩ := factorization M
  rw [← Matrix.charpoly_map,hf]
  apply vietaList_spec f _ _ (spectrum_card hf)
  intro k _
  rw [← trace_power hf]
  unfold powerTrace M
  rw [← Matrix.map_pow,Rat.cast_intCast]
  simp [Matrix.trace]

theorem vieta_coeff (A : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) :
    (vietaList (powerTrace A) n)[i]?.getD 0 = (A.charpoly.coeff i : ℚ) := by
  apply Rat.cast_injective (α := ℂ)
  have h := congrArg (fun P : ℂ[X] => P.coeff i) (vieta_charpoly A)
  simpa [coeff_map,coeff_poly] using h

end PlanarHgas.BitModel.Char
