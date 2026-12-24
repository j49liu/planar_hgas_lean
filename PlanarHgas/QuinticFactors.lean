import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Reduction of the quintic in the threshold example of Section 7.
A Bézout certificate rules out every quadratic or linear factor modulo 3. -/

namespace PlanarHgas

open Polynomial

private theorem quintic_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (X ^ 5 - X + 1 : R[X]).Monic := by
  have h : (X : R[X]).natDegree < (X ^ 5 : R[X]).natDegree := by
    rw [natDegree_X, natDegree_X_pow]
    decide
  refine ((monic_X_pow 5).sub_of_left (degree_lt_degree h)).add_of_left ?_
  apply degree_lt_degree
  rw [natDegree_one, natDegree_sub_eq_left_of_natDegree_lt h, natDegree_X_pow]
  decide

theorem quintic_degree_over (R : Type*) [CommRing R] [Nontrivial R] :
    (X ^ 5 - X + 1 : R[X]).natDegree = 5 := by
  have h : (X ^ 5 - X : R[X]).natDegree = 5 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]
    decide
  rw [natDegree_add_eq_left_of_natDegree_lt, h]
  rw [h, natDegree_one]
  decide

/-- The two polynomials have greatest common divisor one over 𝔽₃. -/
theorem quintic_mod_three_coprime :
    IsCoprime (X ^ 5 - X + 1 : (ZMod 3)[X]) (X ^ 9 - X) := by
  have hc : (3 : (ZMod 3)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 3)[X] 3)
  refine ⟨-X^8 + X^7 - X^6 + X^5 + X^4 - X^3 + X^2 - X + 1,
    X^4 - X^3 + X^2 - X + 1, ?_⟩
  calc
    _ = 1 + (3 : (ZMod 3)[X]) * (X^9 - X^8 + X^7 - X^6 + X^4 - X^3 + X^2 - X) := by ring
    _ = _ := by rw [hc, zero_mul, add_zero]

-- A root in the field of 3 or 9 elements satisfies z⁹ = z.
private theorem small_factor_dvd {f : (ZMod 3)[X]} (hf : Irreducible f)
    (hd : f.natDegree ≤ 2) : f ∣ X ^ 9 - X := by
  letI : Fact (Irreducible f) := ⟨hf⟩
  have hpos := hf.natDegree_pos
  have hdim : Module.finrank (ZMod 3) (AdjoinRoot f) = f.natDegree :=
    (AdjoinRoot.powerBasis hf.ne_zero).finrank
  letI : Module.Finite (ZMod 3) (AdjoinRoot f) :=
    Module.finite_of_finrank_pos (by rw [hdim]; exact hpos)
  letI : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod 3)
  letI : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  have hc : Fintype.card (AdjoinRoot f) = 3 ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), hdim, ZMod.card]
  have h := FiniteField.pow_card (AdjoinRoot.root f)
  rw [hc] at h
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
  rcases (show f.natDegree = 1 ∨ f.natDegree = 2 by omega) with he | he
  · rw [he, pow_one] at h
    rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, h, h]
  · rw [he] at h
    exact h

theorem quintic_mod_three_irreducible : Irreducible (X ^ 5 - X + 1 : (ZMod 3)[X]) := by
  have h1 : (X ^ 5 - X + 1 : (ZMod 3)[X]) ≠ 1 := by
    intro h
    have hdeg := quintic_degree_over (ZMod 3)
    rw [h, natDegree_one] at hdeg
    contradiction
  apply ((quintic_monic _).irreducible_iff_lt_natDegree_lt h1).mpr
  intro g _ hg hd
  rw [Finset.mem_Ioc, quintic_degree_over] at hg
  obtain ⟨f,hf,hfg⟩ := exists_irreducible_of_natDegree_pos hg.1
  have hle := (natDegree_le_of_dvd hfg (ne_zero_of_natDegree_gt hg.1)).trans hg.2
  exact hf.not_isUnit (quintic_mod_three_coprime.isUnit_of_dvd' (hfg.trans hd)
    (small_factor_dvd hf hle))

theorem quintic_integer_irreducible : Irreducible (X ^ 5 - X + 1 : ℤ[X]) := by
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ (quintic_monic ℤ)
  simpa using quintic_mod_three_irreducible

theorem quintic_rational_irreducible : Irreducible (X ^ 5 - X + 1 : ℚ[X]) := by
  simpa using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (quintic_monic ℤ).isPrimitive).mp quintic_integer_irreducible

theorem quintic_mod_two_factorization :
    (X ^ 5 - X + 1 : (ZMod 2)[X]) = (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 1) := by
  have hc : (2 : (ZMod 2)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  symm
  calc
    _ = (X ^ 5 - X + 1) + (2 : (ZMod 2)[X]) * (X^4 + X^3 + X^2 + X) := by ring
    _ = _ := by rw [hc, zero_mul, add_zero]

theorem quintic_mod_two_quadratic :
    (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 ∧
      Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have h₂ : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X, natDegree_X_pow]
    decide
  have hd : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, h₂]
    rw [h₂, natDegree_one]
    decide
  refine ⟨hd, irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) ?_⟩
  intro x
  rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one]
  fin_cases x <;> decide

theorem quintic_mod_two_cubic :
    (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 ∧
      Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) := by
  have h₃ : (X ^ 3 + X ^ 2 : (ZMod 2)[X]).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X_pow]
    decide
  have hd : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt, h₃]
    rw [h₃, natDegree_one]
    decide
  refine ⟨hd, irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) ?_⟩
  intro x
  rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_pow, eval_X, eval_one]
  fin_cases x <;> decide

/-- Both reductions are square-free. Distinct degrees prevent the cubic
factor from dividing the quadratic factor. -/
theorem quintic_mod_two_squarefree : Squarefree (X ^ 5 - X + 1 : (ZMod 2)[X]) := by
  obtain ⟨h₂, f₂⟩ := quintic_mod_two_quadratic
  obtain ⟨h₃, f₃⟩ := quintic_mod_two_cubic
  rw [quintic_mod_two_factorization, squarefree_mul_iff]
  refine ⟨?_, f₂.squarefree, f₃.squarefree⟩
  have h := f₃.isCoprime_or_dvd (X ^ 2 + X + 1)
  apply IsCoprime.isRelPrime
  apply IsCoprime.symm
  apply h.resolve_right
  intro hd
  have hle := natDegree_le_of_dvd hd f₂.ne_zero
  rw [h₂, h₃] at hle
  exact (by decide : ¬ 3 ≤ 2) hle

theorem quintic_mod_three_squarefree : Squarefree (X ^ 5 - X + 1 : (ZMod 3)[X]) :=
  quintic_mod_three_irreducible.squarefree

end PlanarHgas
