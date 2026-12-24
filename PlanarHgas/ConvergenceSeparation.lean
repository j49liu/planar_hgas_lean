import PlanarHgas.ConvergencePolynomial
import PlanarHgas.ConvergenceVandermonde
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Separation at the exponent σ₀ of Proposition 6.5. We use the integral
resultant and the elementary coefficient bound for Mahler measure. -/

namespace PlanarHgas.Newton
open Polynomial Matrix Finset

variable {n τ : ℕ} {P : ℂ[X]}

private theorem enum_prod {s : Finset ℂ} (e : Fin n ≃ s) {M : Type*} [CommMonoid M]
    (f : ℂ → M) : (∏ i, f (e i)) = ∏ z ∈ s, f z :=
  (e.prod_comp (fun x => f x)).trans (s.prod_coe_sort f)

private theorem enum_roots (hs : P.Separable) (e : Fin n ≃ P.roots.toFinset)
    {M : Type*} [CommMonoid M] (f : ℂ → M) :
    (∏ i, f (e i)) = (P.roots.map f).prod := by
  rw [enum_prod, prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs)]

-- Padding the derivative to degree n gives the factor |λ|^(2n).
private theorem resultant_sq (hs : P.Separable) (hdeg : P.natDegree = n)
    (e : Fin n ≃ P.roots.toFinset) :
    ‖P.resultant P.derivative n n‖ =
      (‖P.leadingCoeff‖ ^ n * ‖(vandermonde (fun i => (e i : ℂ))).det‖) ^ 2 := by
  let v (i : Fin n) := (e i : ℂ)
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hterm (i : Fin n) : ‖P.derivative.eval (v i)‖ =
      ‖P.leadingCoeff‖ * ∏ j : Fin n, if i = j then 1 else ‖v i - v j‖ := by
    have hi : v i ∈ P.roots := Multiset.mem_toFinset.mp (e i).property
    have herase : P.roots.toFinset.erase (v i) =
        P.roots.toFinset.filter (fun z => z ≠ v i) := by ext; simp [and_comm]
    rw [derivative_at_root hs hi, norm_mul, norm_prod, herase, prod_filter, ← enum_prod e]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    change (if v j ≠ v i then _ else _) = _
    by_cases h : i = j
    · simp [h]
    · rw [if_pos (hv.ne (Ne.symm h)), if_neg h]
  have hprod := resultant_eq_prod_eval P P.derivative n
    ((natDegree_derivative_le P).trans (by omega)) (IsAlgClosed.splits P)
  rw [hdeg] at hprod
  rw [hprod, ← enum_roots hs e, norm_mul, norm_pow, norm_prod, mul_pow, det_sq]
  change ‖P.leadingCoeff‖ ^ n * (∏ i, ‖P.derivative.eval (v i)‖) = _
  simp_rw [hterm]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, sq, mul_assoc]

private theorem mahler_bound (hdeg : P.natDegree = n)
    (hc : ∀ i, ‖P.coeff i‖ ≤ (2 : ℝ) ^ τ) :
    P.mahlerMeasure ≤ ((n : ℝ) + 1) * 2 ^ τ := by
  apply (mahlerMeasure_le_sum_norm_coeff P).trans
  rw [sum_over_range _ (fun _ => norm_zero), hdeg]
  exact (sum_le_sum (s := range (n + 1)) (fun i _ => hc i)).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one])

private theorem gap_of_mahler (hdeg : P.natDegree = n) (hs : P.Separable)
    (e : Fin n ≃ P.roots.toFinset) {i j : Fin n} (hne : i ≠ j)
    (hc : ∀ k, ‖P.coeff k‖ ≤ (2 : ℝ) ^ τ)
    (hl : 1 ≤ ‖P.resultant P.derivative n n‖) :
    1 / (2 : ℝ) ^ sigma0 n τ < ‖(e i : ℂ) - e j‖ := by
  let v (l : Fin n) := (e l : ℂ)
  let L := ‖P.leadingCoeff‖
  let M := P.mahlerMeasure
  have hL : 0 ≤ L := norm_nonneg _
  have hM : 0 < M := mahlerMeasure_pos_of_ne_zero hs.ne_zero
  have hprod : M = L * ∏ l, max 1 ‖v l‖ := by
    exact (mahlerMeasure_eq_leadingCoeff_mul_prod_roots P).trans
      (congrArg (L * ·) (enum_roots hs e (fun z => max 1 ‖z‖)).symm)
  have hdet : 1 ≤ L ^ n * ‖(vandermonde v).det‖ := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [one_pow]
    exact hl.trans_eq (resultant_sq hs hdeg e)
  have hsize : (n : ℝ) + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
  have hnm : (n : ℝ) * M < 2 ^ (τ + 2 * Nat.clog 2 (n + 1)) := by
    apply (mul_lt_mul_of_pos_right (show (n : ℝ) < 2 ^ Nat.clog 2 (n + 1) by linarith) hM).trans_le
    apply (mul_le_mul_of_nonneg_left (mahler_bound hdeg hc) (by positivity)).trans
    rw [pow_add, pow_mul', sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize
      (by positivity : (0 : ℝ) ≤ 2 ^ τ)) (by positivity)).trans_eq (by ring)
  rw [div_lt_iff₀ (by positivity)]
  calc
    _ ≤ L ^ n * ‖(vandermonde v).det‖ := hdet
    _ ≤ L ^ n * ((n : ℝ) ^ n * ‖v i - v j‖ * (∏ l, max 1 ‖v l‖) ^ n) :=
      mul_le_mul_of_nonneg_left (det_gap v hne) (by positivity)
    _ = ‖v i - v j‖ * ((n : ℝ) * M) ^ n := by rw [hprod, mul_pow, mul_pow]; ring
    _ < _ := by
      rw [sigma0, pow_mul']
      have hv : Function.Injective v := Subtype.val_injective.comp e.injective
      have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr (hv.ne hne))
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hnm (by positivity) (by omega)) hpos

/-- Every two distinct roots of a square-free integer polynomial are
farther apart than 2^(-σ₀), with the exponent of Proposition 6.5. -/
theorem root_separation {D : ℤ[X]} (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) :
    ∀ z ∈ poles D, ∀ w ∈ poles D, z ≠ w →
      1 / (2 : ℝ) ^ sigma0 D.natDegree τ < ‖z - w‖ := by
  let n := D.natDegree
  let P := D.map (algebraMap ℤ ℂ)
  have hdeg : P.natDegree = n := natDegree_map_eq_of_injective
    (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective) D
  let e : Fin n ≃ P.roots.toFinset := (equivFinOfCardEq (poles_card hs)).symm
  have hdet := det_vandermonde_ne_zero_iff.mpr
    (show Function.Injective (fun i => (e i : ℂ)) from Subtype.val_injective.comp e.injective)
  have hl : 0 < ‖P.resultant P.derivative n n‖ := by
    rw [resultant_sq hs hdeg e]
    have hlead := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hs.ne_zero)
    exact sq_pos_of_pos (mul_pos (pow_pos hlead n) (norm_pos_iff.mpr hdet))
  -- The padded resultant is the image of an integer and is nonzero.
  have hone : 1 ≤ ‖P.resultant P.derivative n n‖ := by
    unfold P at hl ⊢
    rw [derivative_map, resultant_map_map] at hl ⊢
    let r := D.resultant D.derivative n n
    change 0 < ‖(r : ℂ)‖ at hl
    change 1 ≤ ‖(r : ℂ)‖
    have hr : r ≠ 0 := fun h => (norm_pos_iff.mp hl) (by rw [h, Int.cast_zero])
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hr
  intro z hz w hw hne
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨w, hw⟩
  have hij : i ≠ j := by
    rintro rfl
    exact hne (congrArg Subtype.val (hi.symm.trans hj))
  simpa only [hi, hj] using gap_of_mahler hdeg hs e hij (coeff_size hc) hone

/-- Proposition 6.5 with the separation, root-size and residue estimates
derived from the two input polynomials and coefficient bounds. -/
theorem prop_convergence {A D : ℤ[X]} {τ₁ : ℕ} (hn : 2 ≤ D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hreal : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (hdeg : A.natDegree < D.natDegree)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ₁) :
    let n := D.natDegree
    let σ := sigma0 n τ
    let p := p1 σ τ
    let q := p2 n σ τ τ₁
    let err (k : ℕ) := ‖approxSum (poles D) (residue A D) k - upperSum (poles D) (residue A D)‖
    (∀ k : ℕ, p + 2 ≤ k → err k ≤ 2 * n * (2 : ℝ) ^ q * Real.exp (-(2 : ℝ) ^ (k - p - 1))) ∧
    (∀ B k : ℕ, 1 ≤ B → p + 1 + Nat.clog 2 (B + q + Nat.clog 2 (2 * n)) ≤ k →
      err k ≤ 1 / (2 : ℝ) ^ B) :=
  polynomial_convergence hn hs hreal hdeg hcD hcA
    (fun z hz w hw hne => (root_separation hs hcD z hz w hw hne).le)

end PlanarHgas.Newton
