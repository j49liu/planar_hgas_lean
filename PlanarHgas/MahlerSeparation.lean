import PlanarHgas.MahlerVandermonde
import PlanarHgas.ConvergencePolynomial
import PlanarHgas.FactorHeight
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Mahler's root separation inequality

Use the unpadded derivative resultant to identify the discriminant.
Its square root contributes exactly n − 1 powers of the leading coefficient,
matching the n − 1 powers of the root factors in the Vandermonde bound.
-/

namespace PlanarHgas.FactorHeight

open Polynomial Matrix Finset Newton

variable {n : ℕ} {P : ℂ[X]} {D : ℤ[X]}

private theorem enum_prod {s : Finset ℂ} (e : Fin n ≃ s) {M : Type*} [CommMonoid M]
    (f : ℂ → M) : (∏ i, f (e i)) = ∏ z ∈ s, f z :=
  (e.prod_comp (fun x => f x)).trans (s.prod_coe_sort f)

private theorem enum_roots (hs : P.Separable) (e : Fin n ≃ P.roots.toFinset)
    {M : Type*} [CommMonoid M] (f : ℂ → M) :
    (∏ i, f (e i)) = (P.roots.map f).prod := by
  rw [enum_prod, prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs)]

private theorem resultant_norm (hs : P.Separable) (hdeg : P.natDegree = n) (hn : 0 < n)
    (e : Fin n ≃ P.roots.toFinset) :
    ‖P.resultant P.derivative n (n-1)‖ = ‖P.leadingCoeff‖ *
      (‖P.leadingCoeff‖ ^ (n-1) * ‖(vandermonde (fun i => (e i : ℂ))).det‖) ^ 2 := by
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
  have hprod := resultant_eq_prod_eval P P.derivative (P.natDegree-1)
    (natDegree_derivative_le P) (IsAlgClosed.splits P)
  rw [hdeg] at hprod
  rw [hprod, ← enum_roots hs e, norm_mul, norm_pow, norm_prod, mul_pow, det_sq]
  change ‖P.leadingCoeff‖ ^ (n-1) * (∏ i, ‖P.derivative.eval (v i)‖) = _
  simp_rw [hterm]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    show ‖P.leadingCoeff‖^n = ‖P.leadingCoeff‖^(n-1) * ‖P.leadingCoeff‖ by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
  ring

theorem discr_norm_eq (hn : 0 < D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (e : Fin D.natDegree ≃ poles D) :
    |(D.discr : ℝ)| =
      (‖(D.map (algebraMap ℤ ℂ)).leadingCoeff‖ ^ (D.natDegree-1) *
        ‖(vandermonde (fun i => (e i : ℂ))).det‖) ^ 2 := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hl := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hs.ne_zero)
  apply mul_left_cancel₀ hl.ne'
  refine Eq.trans ?_ (resultant_norm hs (natDegree_map_eq_of_injective hi _) hn e)
  rw [leadingCoeff_map_of_injective hi, derivative_map, resultant_map_map,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)]
  change ‖(D.leadingCoeff : ℂ)‖ * _ = ‖((_ : ℤ) : ℂ)‖
  rw [Complex.norm_intCast, Complex.norm_intCast]
  push_cast
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul]

theorem discr_ge_one (hn : 0 < D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    1 ≤ |(D.discr : ℝ)| := by
  let e := (equivFinOfCardEq (poles_card hs)).symm
  have hd := det_vandermonde_ne_zero_iff.mpr
    (show Function.Injective (fun i => (e i : ℂ)) from Subtype.val_injective.comp e.injective)
  have hu : 0 < |(D.discr : ℝ)| := by
    rw [discr_norm_eq hn hs e]
    have hl := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hs.ne_zero)
    have hv := norm_pos_iff.mpr hd
    positivity
  have h : D.discr ≠ 0 := by exact_mod_cast (abs_pos.mp hu)
  exact_mod_cast Int.one_le_abs h

private theorem gap_sq (hn : 0 < D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (e : Fin D.natDegree ≃ poles D) {i j : Fin D.natDegree} (hv : (e i : ℂ) ≠ e j) :
    3 * |(D.discr : ℝ)| < (D.natDegree : ℝ) ^ (D.natDegree+2) *
      ‖(e i : ℂ) - e j‖ ^ 2 * ((D.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (D.natDegree-1)) ^ 2 := by
  let v (k : Fin D.natDegree) := (e k : ℂ)
  let L := ‖(D.map (algebraMap ℤ ℂ)).leadingCoeff‖
  have hl : 0 < L := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hs.ne_zero)
  have hprod : (D.map (algebraMap ℤ ℂ)).mahlerMeasure = L * ∏ k, max 1 ‖v k‖ :=
    (mahlerMeasure_eq_leadingCoeff_mul_prod_roots _).trans
      (congrArg (L * ·) (enum_roots hs e (fun z => max 1 ‖z‖)).symm)
  have hg := mul_lt_mul_of_pos_left (vandermonde_gap v (i := i) (j := j) hv)
    (show 0 < (L ^ (D.natDegree-1)) ^ 2 by positivity)
  rw [discr_norm_eq hn hs e, hprod, mul_pow, mul_pow, mul_pow]
  unfold L v at *
  linarith only [hg]

private theorem unsquare {d M δ : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (hm : 0 < M) (hδ : 0 ≤ δ)
    (h : 3 * d < (n : ℝ)^(n+2) * δ^2 * (M^(n-1))^2) :
    √3 * (n : ℝ) ^ (-((n : ℝ)+2)/2) * √d * M ^ (1-(n : ℝ)) < δ := by
  have h₁ : (n : ℝ) ^ (-((n : ℝ)+2)/2) = (√((n : ℝ)^(n+2)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul (by positivity)]
    push_cast
    ring_nf
  have h₂ : M ^ (1-(n : ℝ)) = (M^(n-1))⁻¹ := by
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_neg hm.le, neg_sub]
  rw [h₁,h₂]
  apply (sq_lt_sq₀ (by positivity) hδ).mp
  rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by positivity), Real.sq_sqrt hd, ← div_eq_mul_inv, div_lt_iff₀ (by positivity),
    mul_right_comm, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  linarith only [h]

/-- Mahler's inequality with the discriminant factor retained, for any two roots. -/
theorem mahler_pair (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    {z w : ℂ} (hz : z ∈ poles D) (hw : w ∈ poles D) (hne : z ≠ w) :
    √3 * (D.natDegree : ℝ) ^ (-((D.natDegree : ℝ)+2)/2) * √|(D.discr : ℝ)| *
      (D.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (1-(D.natDegree : ℝ)) < ‖z - w‖ := by
  let e := (equivFinOfCardEq (poles_card hs)).symm
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨w,hw⟩
  have hv : (e i : ℂ) ≠ e j := by simpa only [hi,hj] using hne
  apply unsquare (by omega) (abs_nonneg _) (mahlerMeasure_pos_of_ne_zero hs.ne_zero)
    (norm_nonneg _)
  simpa only [hi,hj] using gap_sq (by omega) hs e hv

private theorem pairs_nonempty (hn : 2 ≤ D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) : (poles D).offDiag.Nonempty := by
  obtain ⟨z,hz,w,hw,h⟩ := one_lt_card.mp
    (show 1 < (poles D).card by rw [poles_card hs]; omega)
  exact ⟨(z,w),mem_offDiag.mpr ⟨hz,hw,h⟩⟩

/-- Least distance between distinct roots of a separable integer polynomial. -/
noncomputable def sep (D : ℤ[X]) (hn : 2 ≤ D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) : ℝ :=
  (poles D).offDiag.inf' (pairs_nonempty hn hs) fun p => ‖p.1 - p.2‖

theorem mahler_separation_discr (hn : 2 ≤ D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    √3 * (D.natDegree : ℝ) ^ (-((D.natDegree : ℝ)+2)/2) * √|(D.discr : ℝ)| *
      (D.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (1-(D.natDegree : ℝ)) < sep D hn hs := by
  apply (lt_inf'_iff _).mpr
  intro p hp
  obtain ⟨hz,hw,hne⟩ := mem_offDiag.mp hp
  exact mahler_pair hn hs hz hw hne

/-- Exact separation bound of Lemma 2.3(iv). -/
theorem mahler_separation (hn : 2 ≤ D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    √3 * (D.natDegree : ℝ) ^ (-((D.natDegree : ℝ)+2)/2) *
      (D.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (1-(D.natDegree : ℝ)) < sep D hn hs := by
  have hm := mahlerMeasure_pos_of_ne_zero hs.ne_zero
  have hd : 1 ≤ √|(D.discr : ℝ)| := by
    simpa using Real.sqrt_le_sqrt (discr_ge_one (by omega) hs)
  apply lt_of_le_of_lt _ (mahler_separation_discr hn hs)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hd) (by positivity)

variable {τ : ℕ}

/-- Cauchy's radius for integer polynomials, with the additive one. -/
theorem cauchy_integer (hd : D ≠ 0) (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ)
    {z : ℂ} (hz : z ∈ poles D) : ‖z‖ ≤ 1 + (2 : ℝ)^τ := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  refine root_size ((Polynomial.map_ne_zero_iff hi).mpr hd) ?_ (coeff_size hc)
    (Multiset.mem_toFinset.mp hz)
  rw [leadingCoeff_map_of_injective hi]
  change 1 ≤ ‖(D.leadingCoeff : ℂ)‖
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hd)

/-- Euclidean norm of the dense coefficient vector. -/
noncomputable def coeffNorm (D : ℤ[X]) : ℝ :=
  √(∑ j ∈ range (D.natDegree + 1), |(D.coeff j : ℝ)| ^ 2)

theorem landau_integer (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) :
    (D.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ coeffNorm D ∧
      coeffNorm D ≤ √((D.natDegree : ℝ)+1) * (2 : ℝ)^τ := by
  let f := D.map (algebraMap ℤ ℂ)
  have hd : f.natDegree = D.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ) _
  have he : (∑ j ∈ f.support, ‖f.coeff j‖ ^ 2) =
      ∑ j ∈ range (D.natDegree + 1), |(D.coeff j : ℝ)| ^ 2 := by
    change f.sum (fun _ a => ‖a‖ ^ 2) = _
    rw [sum_over_range _ (by simp), hd]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    rw [coeff_map]
    change ‖(D.coeff j : ℂ)‖ ^ 2 = _
    rw [Complex.norm_intCast]
  have hm := landau_complex f (coeff_size hc)
  rw [he,hd] at hm
  exact hm

/-- All four assertions of Lemma 2.3. A supplied coefficient bound suffices
even if τ exceeds the least possible bit size. -/
theorem polyfacts (hn : 1 ≤ D.natDegree) (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) :
    let f := D.map (algebraMap ℤ ℂ)
    (∀ z ∈ poles D, ‖z‖ ≤ 1 + (2 : ℝ)^τ) ∧
    (f.mahlerMeasure ≤ coeffNorm D ∧ coeffNorm D ≤ √((D.natDegree : ℝ)+1) * (2 : ℝ)^τ) ∧
    (∀ G : ℤ[X], G.IsPrimitive → G.map (algebraMap ℤ ℚ) ∣ D.map (algebraMap ℤ ℚ) →
      (G.map (algebraMap ℤ ℂ)).mahlerMeasure ≤ f.mahlerMeasure) ∧
    (∀ (hn₂ : 2 ≤ D.natDegree) (hs : f.Separable),
      √3 * (D.natDegree : ℝ) ^ (-((D.natDegree : ℝ)+2)/2) *
        f.mahlerMeasure ^ (1-(D.natDegree : ℝ)) < sep D hn₂ hs) := by
  have hd : D ≠ 0 := ne_zero_of_natDegree_gt (n := 0) hn
  exact ⟨fun _ hz => cauchy_integer hd hc hz, landau_integer hc,
    fun _ hg hdiv => mahler_le_of_primitive hd hg hdiv, fun hn₂ hs => mahler_separation hn₂ hs⟩

end PlanarHgas.FactorHeight
