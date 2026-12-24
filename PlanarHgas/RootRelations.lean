import PlanarHgas.AlgSum
import Mathlib.RingTheory.Radical.Basic

/-! The algebraic core of the equality test in Lemma 9.1. The labels and
a spanning family of rational relations are supplied to the final test. -/

namespace PlanarHgas
open Polynomial UniqueFactorizationMonoid

namespace AlgSum

variable {a : AlgSum} {f : Fin a.count → ℝ}

/-- Include the root 1 even when no summand uses it. -/
noncomputable def rootProduct (a : AlgSum) : ℚ[X] :=
  (X - 1) * ∏ i, (a.labels i).poly.map (algebraMap ℤ ℚ)

/-- The monic square-free part over the rationals. -/
noncomputable def relationPolynomial (a : AlgSum) : ℚ[X] :=
  normalize (radical a.rootProduct)

theorem relationPolynomial_monic (a : AlgSum) : a.relationPolynomial.Monic :=
  monic_normalize radical_ne_zero

theorem relationPolynomial_squarefree (a : AlgSum) : Squarefree a.relationPolynomial :=
  (normalize_associated _).squarefree_iff.mpr squarefree_radical

noncomputable def relationRoots (a : AlgSum) : Finset ℂ :=
  (a.relationPolynomial.map (algebraMap ℚ ℂ)).roots.toFinset

theorem rootProduct_ne_zero (hf : ∀ i, (a.labels i).represents (f i)) :
    a.rootProduct ≠ 0 := by
  refine mul_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℚ)) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  apply (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr
  intro h
  exact (hf i).2.1 (by simp [h])

/-- Taking the monic square-free part preserves the entire complex root set. -/
theorem mem_relationRoots_iff (hp : a.rootProduct ≠ 0) (z : ℂ) :
    z ∈ a.relationRoots ↔ aeval z a.rootProduct = 0 := by
  have hm := (a.relationPolynomial_monic.map (algebraMap ℚ ℂ)).ne_zero
  rw [relationRoots, Multiset.mem_toFinset, mem_roots hm, IsRoot.def,
    eval_map_algebraMap, ← minpoly.dvd_iff, relationPolynomial,
    (normalize_associated _).dvd_iff_dvd_right]
  constructor
  · exact fun h => minpoly.dvd_iff.mp (h.trans radical_dvd_self)
  · intro h
    have hz : IsAlgebraic ℚ z := ⟨_, hp, h⟩
    exact (dvd_radical_iff_of_irreducible (minpoly.irreducible hz.isIntegral) hp).mpr
      (minpoly.dvd_iff.mpr h)

theorem one_mem_relationRoots (hf : ∀ i, (a.labels i).represents (f i)) :
    (1 : ℂ) ∈ a.relationRoots := by
  rw [mem_relationRoots_iff (rootProduct_ne_zero hf)]
  simp [rootProduct]

theorem label_mem_relationRoots (hf : ∀ i, (a.labels i).represents (f i)) (i : Fin a.count) :
    (f i : ℂ) ∈ a.relationRoots := by
  rw [mem_relationRoots_iff (rootProduct_ne_zero hf), rootProduct, _root_.map_mul,
    _root_.map_prod, mul_eq_zero]
  refine Or.inr (Finset.prod_eq_zero_iff.mpr ⟨i, Finset.mem_univ _, ?_⟩)
  rw [← eval_map_algebraMap, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq ℤ ℝ ℂ, ← Polynomial.map_map]
  change ((Polynomial.map (algebraMap ℤ ℝ) (a.labels i).poly).map
    (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ (f i)) = 0
  rw [eval_map, eval₂_at_apply, (hf i).2.2.2.1, map_zero]

/-- A bound on the degree before constructing a relation matrix. -/
theorem relationPolynomial_degree (hf : ∀ i, (a.labels i).represents (f i)) :
    a.relationPolynomial.natDegree ≤ 1 + ∑ i, (a.labels i).poly.natDegree := by
  have hd : a.relationPolynomial ∣ a.rootProduct :=
    (normalize_associated _).dvd.trans radical_dvd_self
  refine (natDegree_le_of_dvd hd (rootProduct_ne_zero hf)).trans ?_
  unfold rootProduct
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · simpa using (natDegree_X_sub_C (1 : ℚ)).le
  · exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => natDegree_map_le)

theorem relationRoots_card (hf : ∀ i, (a.labels i).represents (f i)) :
    a.relationRoots.card ≤ 1 + ∑ i, (a.labels i).poly.natDegree := by
  unfold relationRoots
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_map_le.trans (relationPolynomial_degree hf)))

variable {ι : Type*} [DecidableEq ι]

/-- The label map need not be injective. Every occurrence adds its weight,
including occurrences at the same root as the constant term. -/
def relationVector (a : AlgSum) (one : ι) (label : Fin a.count → ι) : ι → ℚ :=
  Pi.single one a.offset + ∑ i, Pi.single (label i) (a.weights i)

theorem relationVector_apply (a : AlgSum) (one : ι) (label : Fin a.count → ι) (j : ι) :
    a.relationVector one label j =
      (if j = one then a.offset else 0) + ∑ i, if j = label i then a.weights i else 0 := by
  simp only [relationVector, Pi.add_apply, Finset.sum_apply, Pi.single_apply]

variable [Fintype ι]

/-- Rational linear relations among labelled complex numbers. -/
noncomputable def relationSpace (z : ι → ℂ) : Submodule ℚ (ι → ℚ) :=
  LinearMap.ker (Fintype.linearCombination ℚ z)

theorem relationVector_value (one : ι) (label : Fin a.count → ι)
    (z : ι → ℂ) (ho : z one = 1) (hl : ∀ i, z (label i) = (f i : ℂ)) :
    Fintype.linearCombination ℚ z (a.relationVector one label) =
      Complex.ofReal ((a.offset : ℝ) + ∑ i, (a.weights i : ℝ) * f i) := by
  simp only [relationVector, map_add, map_sum, Fintype.linearCombination_apply_single,
    ho, hl, Rat.smul_def, mul_one, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_ratCast]

/-- An arbitrary labelling of the distinct roots of the monic square-free
polynomial supplies both the constant index and the summand indices. -/
noncomputable def labelledVector (hf : ∀ i, (a.labels i).represents (f i))
    (e : ι ≃ ↥a.relationRoots) : ι → ℚ :=
  a.relationVector (e.symm ⟨1, one_mem_relationRoots hf⟩)
    (fun i => e.symm ⟨f i, label_mem_relationRoots hf i⟩)

/-- Algebraic part of the equality test. The finite index type may label
the roots in any order. The proof also covers the empty input sum. -/
theorem zero_iff_relation (hf : ∀ i, (a.labels i).represents (f i))
    (e : ι ≃ ↥a.relationRoots) :
    a.hasValue 0 ↔ labelledVector hf e ∈ relationSpace (fun j => (e j : ℂ)) := by
  have hv : a.hasValue ((a.offset : ℝ) + ∑ i, (a.weights i : ℝ) * f i) := ⟨f, hf, rfl⟩
  rw [relationSpace, LinearMap.mem_ker, labelledVector,
    relationVector_value (f := f) _ _ _ (by simp) (by intro i; simp), Complex.ofReal_eq_zero]
  exact ⟨fun h => AlgSum.unique hv h, fun he => he ▸ hv⟩

/-- If the supplied rational vectors span all the root relations, equality
reduces to consistency of a finite linear system over the rationals. -/
theorem zero_iff_relation_system {κ : Type*} [Fintype κ]
    (hf : ∀ i, (a.labels i).represents (f i)) (e : ι ≃ ↥a.relationRoots)
    (basis : κ → ι → ℚ)
    (hb : Submodule.span ℚ (Set.range basis) = relationSpace (fun j => (e j : ℂ))) :
    a.hasValue 0 ↔ ∃ c : κ → ℚ, ∀ j, ∑ k, c k * basis k j = labelledVector hf e j := by
  rw [zero_iff_relation hf e, ← hb, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end AlgSum
end PlanarHgas
