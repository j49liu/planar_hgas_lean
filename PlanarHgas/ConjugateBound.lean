import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.AlgebraicClosure

/-! Lower bounds from the product of the conjugates of an algebraic integer. -/
namespace PlanarHgas
open Polynomial

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]

theorem conjugate_degree {x : K} {s : Finset ℂ}
    (h : ∀ σ : K →ₐ[ℚ] ℂ, σ x ∈ s) : (minpoly ℚ x).natDegree ≤ s.card := by
  classical
  let p := minpoly ℚ x
  have hp : p.Separable := (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable
  have sub : (p.aroots ℂ).toFinset ⊆ s := by
    intro z hz
    have hmem : z ∈ p.rootSet ℂ := by rw [rootSet_def]; exact hz
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at hmem
    obtain ⟨σ,rfl⟩ := hmem
    exact h σ
  have hs := Finset.card_le_card sub
  rw [aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hp.map),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map] at hs
  exact hs

variable [Algebra K ℂ] [IsScalarTower ℚ K ℂ]

/-- It suffices to bound a finite set containing the images of x under
all embeddings. -/
theorem conjugate_lower_bound {x : K} {s : Finset ℂ} {B : ℝ}
    (hi : IsIntegral ℤ (algebraMap K ℂ x)) (hx : x ≠ 0)
    (h : ∀ σ : K →ₐ[ℚ] ℂ, σ x ∈ s) (hb : 1 ≤ B) (hB : ∀ z ∈ s, ‖z‖ ≤ B) :
    1 ≤ B ^ (s.card - 1) * ‖algebraMap K ℂ x‖ := by
  classical
  let Q := minpoly ℚ x
  let P := Q.map (algebraMap ℚ ℂ)
  let S := P.roots.toFinset
  let a := algebraMap K ℂ x
  have hiq : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hs : P.Separable := (minpoly.irreducible hiq).separable.map
  have hm : P.Monic := (minpoly.monic hiq).map _
  have hmem (z : ℂ) : z ∈ S ↔ ∃ σ : K →ₐ[ℚ] ℂ, σ x = z := by
    change z ∈ (Q.aroots ℂ).toFinset ↔ z ∈ Set.range (fun σ : K →ₐ[ℚ] ℂ => σ x)
    rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly, rootSet_def]
    rfl
  have ha : a ∈ S := (hmem a).mpr ⟨IsScalarTower.toAlgHom ℚ K ℂ,rfl⟩
  have sub : S ⊆ s := by
    intro z hz
    obtain ⟨σ,rfl⟩ := (hmem z).mp hz
    exact h σ
  have hP : P = (minpoly ℤ a).map (algebraMap ℤ ℂ) := by
    unfold P Q a
    rw [← minpoly.algebraMap_eq (algebraMap K ℂ).injective x,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (algebraMap ℤ ℂ)]
  have hlower : 1 ≤ ‖P.eval 0‖ := by
    have hn : P.eval 0 ≠ 0 := by
      rw [← coeff_zero_eq_eval_zero]
      unfold P
      rw [coeff_map]
      exact (_root_.map_ne_zero _).mpr (minpoly.coeff_zero_ne_zero hiq hx)
    rw [hP, ← coeff_zero_eq_eval_zero, coeff_map] at hn ⊢
    change 1 ≤ ‖((minpoly ℤ a).coeff 0 : ℂ)‖
    rw [Complex.norm_intCast]
    have hn' : (minpoly ℤ a).coeff 0 ≠ 0 := fun h => hn (by rw [h,map_zero])
    exact_mod_cast Int.one_le_abs hn'
  have hprod : ‖P.eval 0‖ = ∏ z ∈ S, ‖z‖ := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, hm.leadingCoeff, one_mul]
    unfold S
    rw [← Multiset.toFinset_eq (nodup_roots hs)]
    change ‖∏ z ∈ (⟨P.roots,nodup_roots hs⟩ : Finset ℂ), (0-z)‖ = _
    rw [norm_prod]
    simp only [zero_sub,norm_neg]
  rw [hprod, ← S.prod_erase_mul _ ha] at hlower
  refine hlower.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ ∏ _z ∈ S.erase a, B := Finset.prod_le_prod (fun z _ => norm_nonneg z)
      (fun z hz => hB z (sub (Finset.mem_of_mem_erase hz)))
    _ ≤ B ^ (s.card - 1) := by
      rw [Finset.prod_const, Finset.card_erase_of_mem ha]
      exact pow_le_pow_right₀ hb (Nat.sub_le_sub_right (Finset.card_le_card sub) 1)

end PlanarHgas
