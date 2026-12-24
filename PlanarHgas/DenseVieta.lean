import PlanarHgas.DenseHermiteLinear
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rational coefficients from power sums

Newton's identities recover the coefficients of a monic polynomial in
descending order. Each step appends one new coefficient to the same list
of previously computed values. Multiplicities are retained.
-/

namespace PlanarHgas.DenseRat

open Polynomial

private def nextVieta (p : ℕ → ℚ) (a : List ℚ) (k : ℕ) : ℚ :=
  -(∑ u ∈ Finset.antidiagonal k with u.1 < k, a[u.1]?.getD 0 * p u.2) / k

private def descending (p : ℕ → ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k + 1 =>
    let a := descending p k
    a ++ [nextVieta p a (k + 1)]

/-- Ascending coefficients from power sums up to degree `n`. -/
def vietaList (p : ℕ → ℚ) (n : ℕ) : List ℚ := (descending p n).reverse

private theorem descending_length (p : ℕ → ℚ) (n : ℕ) : (descending p n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [descending, ih]

theorem vietaList_length (p : ℕ → ℚ) (n : ℕ) : (vietaList p n).length = n + 1 := by
  rw [vietaList, List.length_reverse, descending_length]

variable {σ : Type*} [Fintype σ]

private noncomputable def signedSymm (f : σ → ℂ) (k : ℕ) : ℂ :=
  (-1) ^ k * (Finset.univ.val.map f).esymm k

private theorem signedSymm_step (f : σ → ℂ) (k : ℕ) :
    (k : ℂ) * signedSymm f k =
      -(∑ u ∈ Finset.antidiagonal k with u.1 < k, signedSymm f u.1 * ∑ i, f i ^ u.2) := by
  have h := congrArg (MvPolynomial.aeval f : MvPolynomial σ ℂ →ₐ[ℂ] ℂ)
    (MvPolynomial.mul_esymm_eq_sum σ ℂ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_X] at h
  unfold signedSymm
  rw [mul_left_comm, h, ← mul_assoc, ← pow_add,
    show k + (k + 1) = (k + k) + 1 by omega, pow_succ, Even.neg_one_pow ⟨k, rfl⟩]
  simp

private theorem descending_spec (f : σ → ℂ) (p : ℕ → ℚ) (n : ℕ)
    (hp : ∀ k ≤ n, (p k : ℂ) = ∑ i, f i ^ k) :
    ∀ k ≤ n, ((descending p n)[k]?.getD 0 : ℚ) = signedSymm f k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [descending, signedSymm, Multiset.esymm]
  | succ n ih =>
    specialize ih (fun k hk => hp k (by omega))
    intro k hk
    rw [descending]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [List.getElem?_append_right (by rw [descending_length]), descending_length,
        Nat.sub_self]
      change (nextVieta p (descending p n) (n + 1) : ℂ) = _
      unfold nextVieta
      rw [Rat.cast_div, Rat.cast_neg, Rat.cast_natCast, Rat.cast_sum,
        div_eq_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
        mul_comm (signedSymm f _), signedSymm_step]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hu
      have he := Finset.mem_antidiagonal.mp h₁
      rw [Rat.cast_mul, ih _ (by omega), hp _ (by omega)]
    · rw [List.getElem?_append_left (by rw [descending_length]; exact hlt)]
      exact ih k (by omega)

/-- The list gives the full product, including repeated and zero roots. -/
theorem vietaList_spec (f : σ → ℂ) (p : ℕ → ℚ) (n : ℕ) (hn : n = Fintype.card σ)
    (hp : ∀ k ≤ n, (p k : ℂ) = ∑ i, f i ^ k) :
    (poly (vietaList p n)).map (algebraMap ℝ ℂ) = ∏ i, (X - C (f i)) := by
  ext k
  rw [coeff_map, coeff_poly]
  by_cases hk : k ≤ n
  · have hc : (Finset.univ.val.map f).card = n := by simp [hn]
    have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map f) (k := k) (by omega)
    rw [hc, Multiset.map_map] at h
    rw [vietaList, List.getElem?_reverse (by rw [descending_length]; omega), descending_length,
      Nat.add_sub_cancel, Finset.prod_eq_multiset_prod]
    change ((↑((descending p n)[n-k]?.getD 0) : ℝ) : ℂ) = _
    rw [Complex.ofReal_ratCast, descending_spec f p n hp _ (by omega)]
    exact h.symm
  · have hd : (∏ i, (X - C (f i))).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp [hn]
    rw [List.getElem?_eq_none (by rw [vietaList_length]; omega),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]
    simp

end PlanarHgas.DenseRat
