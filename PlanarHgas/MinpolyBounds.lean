import PlanarHgas.Labels
import PlanarHgas.FactorHeightSquarefree
import PlanarHgas.ConvergencePolynomial
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# A gap for nonzero evaluations at a labelled algebraic number

The input polynomial need not be irreducible or square-free. Take a
primitive integer representative of the minimal polynomial of the labelled
root. Its resultant with the test polynomial is a nonzero integer whenever
the test value is nonzero. Bounds on the remaining factors give the gap.
-/

namespace PlanarHgas.TraceTest

open Polynomial FactorHeight Newton

variable {P Q G : ℤ[X]} {l r : ℚ} {x : ℝ} {n τ t : ℕ}

private theorem nonzero (hx : (RootLabel.mk P l r).represents x) : P ≠ 0 :=
  fun h => hx.2.1 (by simp [h])

private theorem minpoly_dvd (hx : (RootLabel.mk P l r).represents x) :
    minpoly ℚ x ∣ P.map (algebraMap ℤ ℚ) := by
  apply minpoly.dvd
  rw [← eval_map_algebraMap, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  exact hx.2.2.2.1

/-- A short primitive relation of the least possible degree. -/
theorem primitive_minpoly (hx : (RootLabel.mk P l r).represents x) (hn : P.natDegree ≤ n)
    (hp : ∀ i, |P.coeff i| ≤ (2 : ℤ)^τ) :
    ∃ G : ℤ[X], G.IsPrimitive ∧ G.natDegree = (minpoly ℚ x).natDegree ∧
      Associated (G.map (algebraMap ℤ ℚ)) (minpoly ℚ x) ∧
      (G.map (algebraMap ℤ ℝ)).eval x = 0 ∧
      ∀ i, |G.coeff i| ≤ (2 : ℤ)^(τ + 2*n) := by
  have hm := minpoly.ne_zero (RootLabel.algebraic hx).isIntegral
  obtain ⟨G, hG, hu⟩ := primitive_associate hm
  have hd : G ∣ P := primitive_dvd hG (hu.dvd.trans (minpoly_dvd hx))
  have hi := FaithfulSMul.algebraMap_injective ℤ ℚ
  have hg := (Polynomial.map_ne_zero_iff hi).mpr (ne_zero_of_dvd_ne_zero (nonzero hx) hd)
  refine ⟨G,hG,?_,hu,?_,fun i => (factor_bits (nonzero hx) hd hp i).trans ?_⟩
  · rw [← natDegree_map_eq_of_injective hi]
    exact le_antisymm (natDegree_le_of_dvd hu.dvd hm) (natDegree_le_of_dvd hu.symm.dvd hg)
  · rw [IsScalarTower.algebraMap_eq ℤ ℚ ℝ, ← Polynomial.map_map]
    apply eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hu.symm.dvd)
    rw [eval_map_algebraMap, minpoly.aeval]
  · exact pow_le_pow_right₀ (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hn) _)

/-- Exponent for the lower bound on a nonzero value of the test polynomial. -/
def evalBits (n τ t : ℕ) := (τ + 2*n)*n + (n + t + (τ+1)*n)*n

theorem evalBits_mono {m u v : ℕ} (hn : m ≤ n) (hu : u ≤ τ) (hv : v ≤ t) :
    evalBits m u v ≤ evalBits n τ t := by
  unfold evalBits
  gcongr

private theorem resultant_nonzero (hg : Irreducible (G.map (algebraMap ℤ ℚ)))
    (hx : (G.map (algebraMap ℤ ℝ)).eval x = 0)
    (he : (Q.map (algebraMap ℤ ℝ)).eval x ≠ 0) : G.resultant Q ≠ 0 := by
  have hc : IsCoprime (G.map (algebraMap ℤ ℚ)) (Q.map (algebraMap ℤ ℚ)) := by
    apply hg.coprime_iff_not_dvd.mpr
    intro h
    have hd := Polynomial.map_dvd (algebraMap ℚ ℝ) h
    rw [Polynomial.map_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hd
    exact he (eval_eq_zero_of_dvd_of_eval_eq_zero hd hx)
  have hn := resultant_ne_zero _ _ hc
  have hi := FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
    resultant_map_map] at hn
  exact fun h => hn (by rw [h, map_zero])

private theorem root_bound (hx : (RootLabel.mk P l r).represents x)
    (hp : ∀ i, |P.coeff i| ≤ (2 : ℤ)^τ) {z : ℂ}
    (hz : z ∈ (P.map (algebraMap ℤ ℂ)).roots) : ‖z‖ ≤ (2 : ℝ)^(τ+1) := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hc : 1 ≤ ‖(P.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective hi]
    change 1 ≤ ‖(P.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr (nonzero hx))
  apply (root_size ((Polynomial.map_ne_zero_iff hi).mpr (nonzero hx)) hc (coeff_size hp) hz).trans
  rw [pow_succ, mul_two]
  exact add_le_add_left (one_le_pow₀ (by norm_num)) _

theorem eval_upper_bound (hq : Q.natDegree ≤ n)
    (hQ : ∀ i, |Q.coeff i| ≤ (2 : ℤ)^t) {z : ℂ} (hz : ‖z‖ ≤ (2 : ℝ)^τ) :
    ‖(Q.map (algebraMap ℤ ℂ)).eval z‖ ≤ (2 : ℝ)^(n+t+τ*n) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hq))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ ((2 : ℝ)^t * (2^τ)^n) ?_).trans
  · rw [Finset.card_range, nsmul_eq_mul, pow_add _ (n+t), pow_add _ n, pow_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))) (by positivity)
  · intro i hi
    rw [norm_mul, norm_pow]
    exact mul_le_mul (coeff_size hQ i) ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (by positivity) (by positivity)

private theorem resultant_norm (G Q : ℤ[X])
    (hs : (G.map (algebraMap ℤ ℂ)).Separable) :
    |(G.resultant Q : ℝ)| = |(G.leadingCoeff : ℝ)| ^ Q.natDegree *
      ∏ z ∈ poles G, ‖(Q.map (algebraMap ℤ ℂ)).eval z‖ := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  rw [← Complex.norm_intCast]
  change ‖algebraMap ℤ ℂ (G.resultant Q)‖ = _
  rw [← resultant_map_map, ← natDegree_map_eq_of_injective hi G,
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    norm_mul, norm_pow, leadingCoeff_map_of_injective hi]
  change ‖(G.leadingCoeff : ℂ)‖ ^ _ * _ = _
  rw [Complex.norm_intCast, ← norm_prod, Finset.prod_eq_multiset_prod,
    poles, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hs)]

private theorem eval_coe (Q : ℤ[X]) (x : ℝ) :
    (Q.map (algebraMap ℤ ℂ)).eval (x : ℂ) =
      Complex.ofReal ((Q.map (algebraMap ℤ ℝ)).eval x) := by
  rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ, ← Polynomial.map_map, eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

/-- A nonzero evaluation at the labelled root has an explicit positive gap.
Only the degree and coefficient bounds of the two integer polynomials enter
the exponent. The input polynomial may have repeated or extraneous roots. -/
theorem eval_lower_bound (hx : (RootLabel.mk P l r).represents x) (hn : P.natDegree ≤ n)
    (hp : ∀ i, |P.coeff i| ≤ (2 : ℤ)^τ) (hq : Q.natDegree ≤ n)
    (hQ : ∀ i, |Q.coeff i| ≤ (2 : ℤ)^t) (he : (Q.map (algebraMap ℤ ℝ)).eval x ≠ 0) :
    1 / (2 : ℝ)^evalBits n τ t ≤ |(Q.map (algebraMap ℤ ℝ)).eval x| := by
  obtain ⟨G, hG, _, hu, hroot, hc⟩ := primitive_minpoly hx hn hp
  have hg : Irreducible (G.map (algebraMap ℤ ℚ)) :=
    hu.irreducible_iff.mpr (minpoly.irreducible (RootLabel.algebraic hx).isIntegral)
  have hd := primitive_dvd hG (hu.dvd.trans (minpoly_dvd hx))
  have hs := hg.separable.map (f := algebraMap ℚ ℂ)
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hs
  have hx' : (x : ℂ) ∈ poles G := by
    rw [poles, Multiset.mem_toFinset, mem_roots hs.ne_zero, IsRoot.def, eval_coe,
      hroot, Complex.ofReal_zero]
  have hcG : (poles G).card ≤ n :=
    (Multiset.toFinset_card_le _).trans ((card_roots' (p := G.map (algebraMap ℤ ℂ))).trans
      (natDegree_map_le.trans ((natDegree_le_of_dvd hd (nonzero hx)).trans hn)))
  have hres : 1 ≤ |(G.resultant Q : ℝ)| := by
    exact_mod_cast Int.one_le_abs (resultant_nonzero hg hroot he)
  rw [resultant_norm _ _ hs, ← Finset.prod_erase_mul _ _ hx', eval_coe, Complex.norm_real,
    Real.norm_eq_abs, ← mul_assoc] at hres
  apply (div_le_iff₀' (by positivity)).mpr
  apply hres.trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [evalBits, pow_add, pow_mul, pow_mul]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg (fun z _ => norm_nonneg _)) (by positivity)
  · apply (pow_le_pow_left₀ (abs_nonneg _)
      (by exact_mod_cast hc G.natDegree : |(G.leadingCoeff : ℝ)| ≤ (2 : ℝ)^(τ + 2*n)) _).trans
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hq
  · have hcard : ((poles G).erase (x : ℂ)).card ≤ n :=
      (Finset.card_le_card (Finset.erase_subset _ _)).trans hcG
    apply le_trans _ (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hcard)
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun z hz => ?_
    apply eval_upper_bound hq hQ
    apply root_bound hx hp
    have hP := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℂ)).mpr
      (nonzero hx)
    apply (mem_roots hP).mpr
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hd)
      ((mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz)))

end PlanarHgas.TraceTest
