import PlanarHgas.Convergence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.FieldTheory.Separable

/-! The root-size and residue estimates for Proposition 6.5. -/

namespace PlanarHgas.Newton
open Polynomial
open scoped ComplexConjugate NNReal

variable {A D : ℂ[X]} {n σ τ τ₁ : ℕ} {z : ℂ}

theorem root_size (hD : D ≠ 0) (hl : 1 ≤ ‖D.leadingCoeff‖)
    (hc : ∀ i, ‖D.coeff i‖ ≤ (2 : ℝ) ^ τ) (hz : z ∈ D.roots) :
    ‖z‖ ≤ 1 + (2 : ℝ) ^ τ := by
  have hsup : (Finset.range D.natDegree).sup (‖D.coeff ·‖₊) ≤ (2 : ℝ≥0) ^ τ := by
    refine Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_
    simpa only [NNReal.coe_pow, NNReal.coe_ofNat] using hc i
  have hl' : 1 ≤ ‖D.leadingCoeff‖₊ := NNReal.coe_le_coe.mp hl
  have hb : D.cauchyBound ≤ (2 : ℝ≥0) ^ τ + 1 := by
    unfold cauchyBound
    exact add_le_add_left ((div_le_self (by positivity) hl').trans hsup) _
  have h := (((mem_roots hD).mp hz).norm_lt_cauchyBound hD).le.trans hb
  simpa only [NNReal.coe_add, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one,
    add_comm] using NNReal.coe_le_coe.mpr h

private theorem numerator_size (hdeg : A.natDegree < n)
    (hc : ∀ i, ‖A.coeff i‖ ≤ (2 : ℝ) ^ τ₁) (hz : ‖z‖ ≤ 1 + (2 : ℝ) ^ τ) :
    ‖A.eval z‖ ≤ (2 : ℝ) ^ (Nat.clog 2 n + τ₁ + (n - 1) * (τ + 2)) := by
  rw [eval_eq_sum_range' hdeg]
  apply (norm_sum_le _ _).trans
  have hn : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hbase : ‖z‖ ≤ (2 : ℝ) ^ (τ + 2) := by linarith only [hz, size_bound τ]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (2 : ℝ) ^ τ₁ * (2 ^ (τ + 2)) ^ (n - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow]
      have hi' := Finset.mem_range.mp hi
      apply mul_le_mul (hc i) _ (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) hbase _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        pow_add _ (Nat.clog 2 n + τ₁), pow_add _ (Nat.clog 2 n),
        Nat.mul_comm (n - 1), pow_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hn (by positivity)

-- Differentiating the split factorization leaves just one nonzero term at z.
theorem derivative_at_root (hs : D.Separable) (hz : z ∈ D.roots) :
    D.derivative.eval z = D.leadingCoeff * ∏ w ∈ D.roots.toFinset.erase z, (z - w) := by
  conv_lhs => rw [(IsAlgClosed.splits D).eq_prod_roots]
  rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hz,
    Finset.prod_eq_multiset_prod, Finset.erase_val, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs)]

private theorem derivative_size (hs : D.Separable) (hl : 1 ≤ ‖D.leadingCoeff‖)
    (hz : z ∈ D.roots) (hsep : ∀ w ∈ D.roots, z ≠ w → 1 / (2 : ℝ) ^ σ ≤ ‖z - w‖) :
    (1 / (2 : ℝ) ^ σ) ^ (D.natDegree - 1) ≤ ‖D.derivative.eval z‖ := by
  rw [derivative_at_root hs hz, norm_mul, norm_prod]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hl)
  have hcard : (D.roots.toFinset.erase z).card = D.natDegree - 1 := by
    rw [Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr hz),
      Multiset.toFinset_card_of_nodup (nodup_roots hs),
      ← (IsAlgClosed.splits D).natDegree_eq_card_roots]
  rw [← hcard, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun i _ => by positivity) fun w hw => ?_
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
  exact hsep w (Multiset.mem_toFinset.mp hmem) hne.symm

/-- The residue bound 2^p₂ follows from the coefficient bound for the
numerator, Cauchy's radius, and the product of the distances to other roots. -/
theorem residue_bound (hs : D.Separable) (hl : 1 ≤ ‖D.leadingCoeff‖)
    (hdeg : A.natDegree < D.natDegree) (hc : ∀ i, ‖A.coeff i‖ ≤ (2 : ℝ) ^ τ₁)
    (hz : z ∈ D.roots) (hsize : ‖z‖ ≤ 1 + (2 : ℝ) ^ τ)
    (hsep : ∀ w ∈ D.roots, z ≠ w → 1 / (2 : ℝ) ^ σ ≤ ‖z - w‖) :
    ‖A.eval z / D.derivative.eval z‖ ≤ (2 : ℝ) ^ p2 D.natDegree σ τ τ₁ := by
  rw [norm_div]
  apply (div_le_div₀ (by positivity) (numerator_size hdeg hc hsize)
    (by positivity) (derivative_size hs hl hz hsep)).trans
  rw [div_pow, one_pow, one_div, div_inv_eq_mul, ← pow_mul, ← pow_add]
  unfold p2
  exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by ring))

noncomputable def poles (D : ℤ[X]) := (D.map (algebraMap ℤ ℂ)).roots.toFinset

noncomputable def residue (A D : ℤ[X]) (z : ℂ) :=
  (A.map (algebraMap ℤ ℂ)).eval z / (D.map (algebraMap ℤ ℂ)).derivative.eval z

theorem coeff_bits (P : ℤ[X]) : ∃ b : ℕ, ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ b := by
  let m := (Finset.range (P.natDegree + 1)).sup (fun i => (P.coeff i).natAbs)
  refine ⟨Nat.clog 2 m, fun i => ?_⟩
  by_cases hi : i ≤ P.natDegree
  · have hi' : (P.coeff i).natAbs ≤ m :=
      Finset.le_sup (f := fun i => (P.coeff i).natAbs) (Finset.mem_range.mpr (by omega))
    have h := hi'.trans (Nat.le_pow_clog (by decide : 1 < 2) m)
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℤ)).mpr h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    positivity

theorem coeff_size {P : ℤ[X]} (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ) (i : ℕ) :
    ‖(P.map (algebraMap ℤ ℂ)).coeff i‖ ≤ (2 : ℝ) ^ τ := by
  rw [coeff_map]
  change ‖(P.coeff i : ℂ)‖ ≤ _
  rw [Complex.norm_intCast]
  exact_mod_cast hc i

private theorem int_ne : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective

theorem poles_card {D : ℤ[X]} (hs : (D.map (algebraMap ℤ ℂ)).Separable) :
    (poles D).card = D.natDegree := by
  rw [poles, Multiset.toFinset_card_of_nodup (nodup_roots hs),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map_eq_of_injective int_ne]

theorem poles_conj {D : ℤ[X]} (hD : D ≠ 0) (hz : z ∈ poles D) : conj z ∈ poles D := by
  have hd := (Polynomial.map_ne_zero_iff int_ne).mpr hD
  rw [poles, Multiset.mem_toFinset, mem_roots hd] at hz ⊢
  have h := hz.map (f := starRingEnd ℂ)
  rw [map_map, RingHom.ext_int ((starRingEnd ℂ).comp (algebraMap ℤ ℂ)) (algebraMap ℤ ℂ)] at h
  exact h

theorem poles_nonreal {D : ℤ[X]} (hD : D ≠ 0)
    (hreal : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (hz : z ∈ poles D) : z.im ≠ 0 := by
  have hd := (Polynomial.map_ne_zero_iff int_ne).mpr hD
  rw [poles, Multiset.mem_toFinset, mem_roots hd, IsRoot] at hz
  intro hi
  have he : (z.re : ℂ) = z := Complex.ext rfl hi.symm
  apply Complex.ofReal_ne_zero.mpr (hreal z.re)
  change Complex.ofRealHom ((D.map (algebraMap ℤ ℝ)).eval z.re) = 0
  rw [← eval_map_apply, map_map,
    RingHom.ext_int (Complex.ofRealHom.comp (algebraMap ℤ ℝ)) (algebraMap ℤ ℂ)]
  exact (congrArg (fun w => (D.map (algebraMap ℤ ℂ)).eval w) he).trans hz

/-- Both bounds of Proposition 6.5 for integer polynomials. The only
quantitative root hypothesis is the pairwise separation bound. -/
theorem polynomial_convergence {A D : ℤ[X]} (hn : 2 ≤ D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hreal : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (hdeg : A.natDegree < D.natDegree)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ₁)
    (hsep : ∀ z ∈ poles D, ∀ w ∈ poles D, z ≠ w →
      1 / (2 : ℝ) ^ sigma0 D.natDegree τ ≤ ‖z - w‖) :
    let n := D.natDegree
    let σ := sigma0 n τ
    let p := p1 σ τ
    let q := p2 n σ τ τ₁
    let err (k : ℕ) := ‖approxSum (poles D) (residue A D) k - upperSum (poles D) (residue A D)‖
    (∀ k : ℕ, p + 2 ≤ k → err k ≤ 2 * n * (2 : ℝ) ^ q * Real.exp (-(2 : ℝ) ^ (k - p - 1))) ∧
    (∀ B k : ℕ, 1 ≤ B → p + 1 + Nat.clog 2 (B + q + Nat.clog 2 (2 * n)) ≤ k →
      err k ≤ 1 / (2 : ℝ) ^ B) := by
  intro n σ p q err
  have hD : D ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hd := (Polynomial.map_ne_zero_iff int_ne).mpr hD
  have hl : 1 ≤ ‖(D.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective int_ne]
    change 1 ≤ ‖(D.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hD)
  have hnr (z : ℂ) (hz : z ∈ poles D) := poles_nonreal hD hreal hz
  have hgap (z : ℂ) (hz : z ∈ poles D) : 1 / (2 : ℝ) ^ σ ≤ ‖z - conj z‖ :=
    hsep z hz _ (poles_conj hD hz) (fun he => hnr z hz (Complex.conj_eq_iff_im.mp he.symm))
  have hsize (z : ℂ) (hz : z ∈ poles D) :=
    root_size hd hl (coeff_size hcD) (Multiset.mem_toFinset.mp hz)
  have hres (z : ℂ) (hz : z ∈ poles D) : ‖residue A D z‖ ≤ (2 : ℝ) ^ q := by
    have hdeg' : (A.map (algebraMap ℤ ℂ)).natDegree < (D.map (algebraMap ℤ ℂ)).natDegree := by
      simpa only [natDegree_map_eq_of_injective int_ne] using hdeg
    have h := residue_bound (σ := σ) hs hl hdeg' (coeff_size hcA)
      (Multiset.mem_toFinset.mp hz) (hsize z hz) (fun w hw => hsep z hz w (Multiset.mem_toFinset.mpr hw))
    rw [natDegree_map_eq_of_injective int_ne] at h
    exact h
  have hcard : (poles D).card = n := poles_card hs
  constructor
  · intro k hk
    have h := convergence hnr hgap hsize hres hk
    rw [hcard] at h
    exact h
  · intro B k hB hk
    exact precision hnr (by omega) hgap hsize hres hB (by rwa [hcard])

end PlanarHgas.Newton
