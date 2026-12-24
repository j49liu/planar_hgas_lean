import PlanarHgas.Separation
import PlanarHgas.MahlerSeparation

/-!
# The discriminant multiplier in Lemma 6.6

Identify the positive integer Δ used in the paper with the absolute value
of the product of scaled derivatives times a power of the leading coefficient.
-/

namespace PlanarHgas.Newton
open Polynomial
noncomputable section

def delta (D : ℤ[X]) : ℤ := |D.discr| * |D.leadingCoeff| ^ (D.natDegree ^ 2)

variable {A D : ℤ[X]} {τ : ℕ}

theorem delta_pos (hn : 0 < D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    0 < delta D := by
  have hdisc : (1 : ℤ) ≤ |D.discr| := by exact_mod_cast FactorHeight.discr_ge_one hn hs
  have hlead := abs_pos.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))
  exact mul_pos (by omega) (pow_pos hlead _)

/-- The unpadded derivative resultant has integer value ±λ disc(D).
The exponents below include the leading coefficients in all n scaled derivatives. -/
private theorem delta_signed (hn : 0 < D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    ∃ m : ℤ, |m| = delta D ∧
      (m : ℂ) = scale D * (D.leadingCoeff : ℂ) ^ (2 * D.natDegree - 2) := by
  let n := D.natDegree
  let κ := n * (n-1) / 2
  let P := D.map (algebraMap ℤ ℂ)
  let l := (D.leadingCoeff : ℂ)
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hr := resultant_eq_prod_eval P P.derivative (P.natDegree-1)
    (natDegree_derivative_le P) (IsAlgClosed.splits P)
  have hr' : (-1 : ℂ) ^ κ * l * D.discr =
      l ^ (n-1) * ∏ z ∈ poles D, P.derivative.eval z := by
    unfold P at hr
    rw [natDegree_map_eq_of_injective hi, leadingCoeff_map_of_injective hi,
      derivative_map, resultant_map_map, resultant_deriv (natDegree_pos_iff_degree_pos.mp hn),
      map_mul, map_mul, map_pow, map_neg, map_one] at hr
    rw [Finset.prod_eq_multiset_prod, poles, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hs)]
    unfold P
    rw [derivative_map]
    exact hr
  refine ⟨(-1)^κ * D.discr * D.leadingCoeff ^ (n^2),?_,?_⟩
  · rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_pow]; rfl
  push_cast
  have hex : n ^ 2 = (n-1) * n + (n-1) + 1 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from hn.ne')
    rw [hr, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  rw [scale, Finset.prod_mul_distrib, Finset.prod_const, poles_card hs]
  change (-1 : ℂ)^κ * D.discr * l^(n^2) =
    (l^(n-1))^n * (∏ z ∈ poles D, P.derivative.eval z) * l^(2*n-2)
  rw [hex,pow_succ,pow_add,show 2*n-2=(n-1)+(n-1) by omega,pow_add, pow_mul]
  linear_combination (l^(n-1))^n * l^(n-1) * hr'

theorem delta_integral (hn : 0 < D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) (hdeg : A.natDegree < D.natDegree)
    {z : ℂ} (hz : z ∈ poles D) : IsIntegral ℤ ((delta D : ℂ) * residue A D z) := by
  obtain ⟨m,hm,he⟩ := delta_signed hn hs
  have hi : IsIntegral ℤ ((m : ℂ) * residue A D z) := by
    rw [he, mul_right_comm]
    exact (scaled_integral hs hdeg z hz).mul
      ((show IsIntegral ℤ (D.leadingCoeff : ℂ) from isIntegral_algebraMap).pow _)
  rw [← hm]
  rcases le_total 0 m with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Int.cast_neg, neg_mul]
    exact hi.neg

/-- Pairwise differences are counted as ordered pairs, avoiding an ordering
of the complex roots. -/
theorem delta_norm (hn : 0 < D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    (delta D : ℝ) =
      |(D.leadingCoeff : ℝ)| ^ (D.natDegree^2 + 2 * D.natDegree - 2) *
        ∏ z ∈ poles D, ∏ w ∈ (poles D).erase z, ‖z-w‖ := by
  obtain ⟨m,hm,he⟩ := delta_signed hn hs
  have hp (z : ℂ) (hz : z ∈ poles D) :
      ‖(D.leadingCoeff : ℂ) ^ (D.natDegree - 1) *
        (D.map (algebraMap ℤ ℂ)).derivative.eval z‖ =
        |(D.leadingCoeff : ℝ)|^D.natDegree * ∏ w ∈ (poles D).erase z, ‖z-w‖ := by
    rw [derivative_at_root hs (Multiset.mem_toFinset.mp hz),
      leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    change ‖_ * ((D.leadingCoeff : ℂ) * _)‖ = _
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, norm_mul, norm_pow,
      Complex.norm_intCast, norm_prod]
    rfl
  rw [← hm, Int.cast_abs, ← Complex.norm_intCast, he, norm_mul, norm_pow,
    Complex.norm_intCast, scale, norm_prod, Finset.prod_congr rfl hp, Finset.prod_mul_distrib,
    Finset.prod_const, poles_card hs, mul_right_comm, ← pow_mul, ← pow_add]
  rw [show D.natDegree * D.natDegree + (2 * D.natDegree - 2) =
        D.natDegree^2 + 2 * D.natDegree - 2 by rw [sq]; omega]

theorem delta_bound (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) :
    (delta D : ℝ) ≤ (2 : ℝ) ^ scaleBits D.natDegree τ := by
  let n := D.natDegree
  have hp (z : ℂ) (hz : z ∈ poles D) :
      (∏ w ∈ (poles D).erase z, ‖z-w‖) ≤ (2 ^ (τ+2) : ℝ) ^ (n-1) := by
    have hsize {u : ℂ} := FactorHeight.cauchy_integer (z := u)
      (ne_zero_of_natDegree_gt (n := 0) (by omega : 0 < D.natDegree)) hc
    rw [← show (poles D).card = n from poles_card hs,
      ← Finset.card_erase_of_mem hz, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun w hw => (norm_sub_le z w).trans ?_
    rw [pow_add]
    linarith only [hsize hz, hsize (Finset.mem_erase.mp hw).2,
      show 1 ≤ (2 : ℝ)^τ from one_le_pow₀ (by norm_num)]
  have hlead : |(D.leadingCoeff : ℝ)| ≤ 2 ^ τ := by exact_mod_cast hc n
  rw [delta_norm (by omega) hs, scaleBits, pow_add, pow_mul', pow_mul',
    pow_mul' (2^(_+_) : ℝ)]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hlead _) ?_
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  exact (Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) hp).trans_eq
    (by rw [Finset.prod_const, poles_card hs])

end
end PlanarHgas.Newton
