import PlanarHgas.ConvergencePolynomial
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! A common algebraic-integer scale for the simple residues of Section 6. -/

namespace PlanarHgas.Newton
open Polynomial

/-- Multiplying the derivative values after scaling each of them by the same
power of the leading coefficient clears all residue denominators. -/
noncomputable def scale (D : ℤ[X]) : ℂ :=
  ∏ z ∈ poles D, ((D.leadingCoeff : ℂ) ^ (D.natDegree - 1) *
    (D.map (algebraMap ℤ ℂ)).derivative.eval z)

private theorem scale_leading {D : ℤ[X]} :
    (D.map (algebraMap ℤ ℂ)).leadingCoeff = (D.leadingCoeff : ℂ) :=
  leadingCoeff_map_of_injective (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective) D

private theorem pole_derivative_ne {D : ℤ[X]} (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    {z : ℂ} (hz : z ∈ poles D) : (D.map (algebraMap ℤ ℂ)).derivative.eval z ≠ 0 := by
  rw [derivative_at_root hs (Multiset.mem_toFinset.mp hz)]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hs.ne_zero) (Finset.prod_ne_zero_iff.mpr ?_)
  exact fun _ hw => sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm

theorem scale_nonzero {D : ℤ[X]} (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    scale D ≠ 0 := by
  have hlead := leadingCoeff_ne_zero.mpr hs.ne_zero
  rw [scale_leading] at hlead
  exact Finset.prod_ne_zero_iff.mpr fun _ hz =>
    mul_ne_zero (pow_ne_zero _ hlead) (pole_derivative_ne hs hz)

-- The root z may fail to be integral. The leading coefficient times z is
-- integral, so the degree bound lets us clear each term in the evaluation.
private theorem scaled_eval {A D : ℤ[X]} (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hdeg : A.natDegree < D.natDegree) {z : ℂ} (hz : z ∈ poles D) :
    IsIntegral ℤ ((D.leadingCoeff : ℂ) ^ (D.natDegree - 1) *
      (A.map (algebraMap ℤ ℂ)).eval z) := by
  have hroot : aeval z D = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have hlead : IsIntegral ℤ (D.leadingCoeff : ℂ) := isIntegral_algebraMap
  have hz' : IsIntegral ℤ ((D.leadingCoeff : ℂ) * z) := by
    simpa only [zsmul_eq_mul] using isIntegral_leadingCoeff_smul D z hroot
  have hdeg' : (A.map (algebraMap ℤ ℂ)).natDegree < D.natDegree := by
    rwa [natDegree_map_eq_of_injective
      (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective)]
  rw [eval_eq_sum_range' hdeg', Finset.mul_sum]
  apply IsIntegral.sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hpower : D.natDegree - 1 - i + i = D.natDegree - 1 := by omega
  rw [coeff_map]
  have hterm := ((hlead.pow (D.natDegree - 1 - i)).mul
    (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := A.coeff i))).mul (hz'.pow i)
  rw [mul_pow, mul_mul_mul_comm, ← pow_add, hpower] at hterm
  exact hterm

theorem scaled_integral {A D : ℤ[X]} (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hdeg : A.natDegree < D.natDegree) (z : ℂ) (hz : z ∈ poles D) :
    IsIntegral ℤ (scale D * residue A D z) := by
  let f := fun w : ℂ => (D.leadingCoeff : ℂ) ^ (D.natDegree - 1) *
    (D.map (algebraMap ℤ ℂ)).derivative.eval w
  have hrest : IsIntegral ℤ (∏ w ∈ (poles D).erase z, f w) := by
    apply IsIntegral.prod
    intro w hw
    unfold f
    rw [derivative_map]
    exact scaled_eval hs (natDegree_derivative_lt (by omega)) (Finset.mem_erase.mp hw).2
  have hscale : scale D = f z * ∏ w ∈ (poles D).erase z, f w :=
    (Finset.mul_prod_erase _ f hz).symm
  rw [hscale, mul_right_comm, residue]
  apply IsIntegral.mul _ hrest
  unfold f
  rw [mul_assoc, mul_div_cancel₀ _ (pole_derivative_ne hs hz)]
  exact scaled_eval hs hdeg hz

private theorem distance_bound {D : ℤ[X]} {τ : ℕ}
    (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) {z w : ℂ}
    (hz : z ∈ poles D) (hw : w ∈ poles D) : ‖z - w‖ ≤ (2 : ℝ) ^ (τ + 2) := by
  have hD : D ≠ 0 := by
    intro h
    exact hs.ne_zero (by rw [h, Polynomial.map_zero])
  have hl : 1 ≤ ‖(D.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    rw [scale_leading, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hD)
  have hc (i : ℕ) : ‖(D.map (algebraMap ℤ ℂ)).coeff i‖ ≤ (2 : ℝ) ^ τ := by
    rw [coeff_map]
    change ‖(D.coeff i : ℂ)‖ ≤ _
    rw [Complex.norm_intCast]
    exact_mod_cast hcD i
  have hsize (a : ℂ) (ha : a ∈ poles D) :=
    root_size hs.ne_zero hl hc (Multiset.mem_toFinset.mp ha)
  have h1 : (1 : ℝ) ≤ 2 ^ τ := one_le_pow₀ (by norm_num)
  refine (norm_sub_le z w).trans ?_
  rw [pow_add]
  linarith only [h1, hsize z hz, hsize w hw]

/-- The product of the scaled derivatives uses only n² powers of the
leading coefficient, so it fits the stated discriminant-based bound. -/
theorem scale_bound {D : ℤ[X]} {τ : ℕ} (hn : 2 ≤ D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) :
    ‖scale D‖ ≤ (2 : ℝ) ^ ((D.natDegree ^ 2 + 2 * D.natDegree - 2) * τ +
      D.natDegree * (D.natDegree - 1) * (τ + 2)) := by
  let n := D.natDegree
  have hcard : (poles D).card = n := poles_card hs
  have hl : ‖(D.leadingCoeff : ℂ)‖ ≤ (2 : ℝ) ^ τ := by
    rw [Complex.norm_intCast]
    exact_mod_cast hcD D.natDegree
  have hprod (z : ℂ) (hz : z ∈ poles D) :
      (∏ w ∈ (poles D).erase z, ‖z - w‖) ≤ ((2 : ℝ) ^ (τ + 2)) ^ (n - 1) := by
    rw [← hcard, ← Finset.card_erase_of_mem hz, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun _ hw => distance_bound hs hcD hz (Finset.mem_erase.mp hw).2)
  rw [scale, norm_prod]
  calc
    _ ≤ ∏ _z ∈ poles D, ((2 : ℝ) ^ τ) ^ n * (2 ^ (τ + 2)) ^ (n - 1) := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun z hz => ?_
      rw [derivative_at_root hs (Multiset.mem_toFinset.mp hz), scale_leading,
        norm_mul, norm_pow, norm_mul, norm_prod, ← mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ D.natDegree)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hl n) (hprod z hz)
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = (2 : ℝ) ^ (n ^ 2 * τ + n * (n - 1) * (τ + 2)) := by
      rw [Finset.prod_const, hcard, mul_pow, ← pow_mul', ← pow_mul', ← pow_mul',
        ← pow_mul', ← pow_add]
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right τ (by unfold n; omega)) _

end PlanarHgas.Newton
