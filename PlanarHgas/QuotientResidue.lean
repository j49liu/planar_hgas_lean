import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The remainder functional of Lemma 6.4(i), via Lagrange interpolation. -/

namespace PlanarHgas.Newton

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Extract the coefficient just below the degree of D and divide by its
leading coefficient. Polynomial division allows nonmonic denominators. -/
def ell (D φ : K[X]) : K :=
  (φ % D).coeff (D.natDegree - 1) / D.leadingCoeff

theorem ell_map {L : Type*} [Field L] (f : K →+* L) (D φ : K[X]) :
    ell (D.map f) (φ.map f) = f (ell D φ) := by
  rw [ell, ell, ← Polynomial.map_mod, natDegree_map, coeff_map, leadingCoeff_map, map_div₀]

theorem eval_remainder {D : K[X]} (φ : K[X]) {z : K} (hz : D.eval z = 0) :
    (φ % D).eval z = φ.eval z := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, eval_sub, eval_mul, hz, zero_mul, sub_zero]

variable [DecidableEq K] {D : K[X]}

theorem degree_remainder_lt_card (hs : D.Splits) (hd : D.Separable) (φ : K[X]) :
    (φ % D).degree < (D.roots.toFinset.card : WithBot ℕ) := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hd), ← hs.natDegree_eq_card_roots,
    ← degree_eq_natDegree hd.ne_zero]
  exact degree_mod_lt φ hd.ne_zero

private theorem nodal_factorization (hs : D.Splits) (hd : D.Separable) :
    D = C D.leadingCoeff * Lagrange.nodal D.roots.toFinset id := by
  refine hs.eq_prod_roots.trans (congrArg (C D.leadingCoeff * ·) ?_)
  change _ = (D.roots.toFinset.val.map fun z => X - C z).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hd)]

private theorem derivative_at_node (hs : D.Splits) (hd : D.Separable) (z : K) :
    D.derivative.eval z = D.leadingCoeff *
      (Lagrange.nodal D.roots.toFinset id).derivative.eval z := by
  have h := congrArg (fun p : K[X] => p.derivative.eval z) (nodal_factorization hs hd)
  simpa only [derivative_C_mul, eval_mul, eval_C] using h

/-- For a separable split polynomial, the top coefficient of the interpolated
remainder gives the sum of the simple-pole coefficients. -/
theorem ell_eq_sum_of_splits (hs : D.Splits) (hd : D.Separable) (φ : K[X]) :
    ell D φ = ∑ z ∈ D.roots.toFinset, φ.eval z / D.derivative.eval z := by
  have hcard : D.roots.toFinset.card = D.natDegree :=
    (Multiset.toFinset_card_of_nodup (nodup_roots hd)).trans hs.natDegree_eq_card_roots.symm
  have htop := Lagrange.coeff_eq_sum Function.injective_id.injOn
    (degree_remainder_lt_card hs hd φ)
  rw [hcard] at htop
  rw [ell, htop, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  have he : D.eval z = 0 := (mem_roots hd.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have hnode := Lagrange.eval_nodal_derivative_eval_node_eq (v := @id K) hz
  rw [Lagrange.eval_nodal] at hnode
  simp only [id_eq] at hnode ⊢
  rw [eval_remainder φ he, derivative_at_node hs hd z, hnode, mul_comm D.leadingCoeff,
    div_mul_eq_div_div]

/-- The same coefficients occur in the partial fraction expansion. This
includes removable singularities and the polynomial part of an improper fraction. -/
theorem simple_fractions (hs : D.Splits) (hd : D.Separable) (φ : K[X])
    {t : K} (ht : D.eval t ≠ 0) :
    φ.eval t / D.eval t = (φ / D).eval t +
      ∑ z ∈ D.roots.toFinset, (φ.eval z / D.derivative.eval z) / (t - z) := by
  have he (z : K) (hz : z ∈ D.roots.toFinset) : D.eval z = 0 :=
    (mem_roots hd.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have ht' (z : K) (hz : z ∈ D.roots.toFinset) : t ≠ id z :=
    fun h => ht (h.symm ▸ he z hz)
  have hD : D.eval t = D.leadingCoeff * (Lagrange.nodal D.roots.toFinset id).eval t := by
    simpa only [eval_mul, eval_C] using congrArg (eval t) (nodal_factorization hs hd)
  have hn : (Lagrange.nodal D.roots.toFinset id).eval t ≠ 0 :=
    right_ne_zero_of_mul (hD ▸ ht)
  have hr := Lagrange.eq_interpolate Function.injective_id.injOn
    (degree_remainder_lt_card hs hd φ)
  have hq : φ.eval t / D.eval t = (φ / D).eval t + (φ % D).eval t / D.eval t := by
    rw [EuclideanDomain.mod_eq_sub_mul_div, eval_sub, eval_mul, sub_div,
      mul_div_cancel_left₀ _ ht, add_sub_cancel]
  rw [hq, add_right_inj]
  conv_lhs => lhs; rw [hr, Lagrange.eval_interpolate_not_at_node _ ht']
  rw [hD, mul_comm D.leadingCoeff, mul_div_mul_left _ _ hn, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hz, derivative_at_node hs hd z]
  simp only [id_eq, eval_remainder φ (he z hz), div_eq_mul_inv, mul_inv]
  ring

/-- The complex version of the remainder identity. -/
theorem ell_eq_sum {D : ℂ[X]} (hd : D.Separable) (φ : ℂ[X]) :
    ell D φ = ∑ z ∈ D.roots.toFinset, φ.eval z / D.derivative.eval z :=
  ell_eq_sum_of_splits (IsAlgClosed.splits D) hd φ

end

end PlanarHgas.Newton
