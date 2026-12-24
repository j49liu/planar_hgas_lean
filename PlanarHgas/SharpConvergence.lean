import PlanarHgas.MahlerSeparation
import PlanarHgas.NewtonQuery

/-!
# Intermediate bounds in Proposition 6.5

These inequalities retain the Mahler constant, the exact factor n in the
numerator estimate, and the separation itself in the derivative estimate.
-/
namespace PlanarHgas.Newton
open Polynomial FactorHeight
open scoped ComplexConjugate

variable {A D : ℤ[X]} {n τ τ₁ : ℕ} {z : ℂ}

private theorem dyadic_mahler (hn : 2 ≤ n) (τ : ℕ) :
    1 / (2 : ℝ)^sigma0 n τ ≤
      √3 * (n : ℝ) ^ (-((n : ℝ)+2)/2) *
        (√((n : ℝ)+1) * 2^τ) ^ (1-(n : ℝ)) := by
  let b := (2 : ℝ) ^ Nat.clog 2 (n+1)
  let M := √((n : ℝ)+1) * 2^τ
  have h : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : (n : ℝ) + 1 ≤ b := by unfold b; exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n+1)
  have hl : 1 ≤ √((n : ℝ)+1) := by
    simp
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by norm_num))
  have hm' : M ≤ b * 2^τ := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.sqrt_le_iff.mpr ⟨by linarith, hb.trans (by nlinarith)⟩)
  have hp : (n : ℝ) ^ (((n : ℝ)+2)/2) ≤ b ^ n := by
    apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n : ℝ))
      (by linarith : ((n : ℝ)+2)/2 ≤ (n : ℝ))).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hm'' : M ^ ((n : ℝ)-1) ≤ (b * 2^τ)^n := by
    apply (Real.rpow_le_rpow_of_exponent_le hm
      (by linarith : (n : ℝ)-1 ≤ (n : ℝ))).trans
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) hm' _
  have ht : (n : ℝ) ^ (((n : ℝ)+2)/2) * M ^ ((n : ℝ)-1) ≤ 2^sigma0 n τ := by
    refine (mul_le_mul hp hm'' (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow,sigma0,pow_mul',pow_add,pow_mul',sq]
    unfold b
    ring
  change _ ≤ √3 * _ * M ^ (1-(n : ℝ))
  rw [neg_div, Real.rpow_neg (by positivity), ← neg_sub, Real.rpow_neg (by positivity),
    mul_assoc, ← mul_inv]
  apply le_trans _ (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ √3 by norm_num))
  rw [one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr ht

theorem sep_sigma0 (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) :
    let n := D.natDegree
    let L := √3 * (n : ℝ) ^ (-((n : ℝ)+2)/2) *
      (√((n : ℝ)+1) * 2^τ) ^ (1-(n : ℝ))
    1 / (2 : ℝ)^sigma0 n τ ≤ L ∧ L < sep D hn hs := by
  intro n L
  obtain ⟨hm,hc'⟩ := landau_integer hc
  have h : 2 ≤ (D.natDegree : ℝ) := by exact_mod_cast hn
  refine ⟨dyadic_mahler hn τ, lt_of_le_of_lt ?_ (mahler_separation hn hs)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (mahlerMeasure_pos_of_ne_zero hs.ne_zero)
      (hm.trans hc') (by linarith)) (by positivity)

private theorem sep_le (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    {w : ℂ} (hz : z ∈ poles D) (hw : w ∈ poles D) (hne : z ≠ w) :
    sep D hn hs ≤ ‖z-w‖ :=
  Finset.inf'_le _ (Finset.mem_offDiag.mpr ⟨hz,hw,hne⟩ : (z,w) ∈ (poles D).offDiag)

theorem imag_lower (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (hz : z ∈ poles D) (hi : z.im ≠ 0) :
    sep D hn hs ≤ 2 * |z.im| ∧ 1 / (2 : ℝ)^(sigma0 D.natDegree τ + 1) < |z.im| := by
  have hd := ne_zero_of_natDegree_gt (n := 0) (by omega : 0 < D.natDegree)
  have hne : z ≠ conj z := by
    intro h
    have he := congrArg Complex.im h
    rw [Complex.conj_im] at he
    exact hi (by linarith)
  have hl := sep_le hn hs hz (poles_conj hd hz) hne
  simp only [Complex.sub_conj,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),mul_one] at hl
  obtain ⟨h₁,h₂⟩ := sep_sigma0 hn hs hc
  refine ⟨hl,?_⟩
  rw [pow_succ, show 1 / ((2 : ℝ)^sigma0 D.natDegree τ * 2) =
    1 / ((2 : ℝ)^sigma0 D.natDegree τ) / 2 by field_simp]
  linarith

theorem derivative_lower (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (hz : z ∈ poles D) :
    let n := D.natDegree
    1 / (2 : ℝ)^(sigma0 n τ * (n-1)) ≤ (sep D hn hs)^(n-1) ∧
    (sep D hn hs)^(n-1) ≤ ‖(D.map (algebraMap ℤ ℂ)).derivative.eval z‖ := by
  intro n
  obtain ⟨h₁,h₂⟩ := sep_sigma0 hn hs hc
  have hp := h₁.trans h₂.le
  have hnon := le_trans (by positivity) hp
  have hl : 1 ≤ ‖(D.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    change 1 ≤ ‖(D.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    have hd := ne_zero_of_natDegree_gt (n := 0) (by omega : 0 < D.natDegree)
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hd)
  constructor
  · simpa only [div_pow,one_pow,← pow_mul] using
      pow_le_pow_left₀ (by positivity) hp (n-1)
  · rw [derivative_at_root hs (Multiset.mem_toFinset.mp hz),norm_mul,norm_prod]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hl)
    rw [← show (poles D).card = n from poles_card hs, ← Finset.card_erase_of_mem hz,
      ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hnon)
      (fun w hw => sep_le hn hs hz (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm)

theorem numerator_upper (ha : A.natDegree < D.natDegree)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ₁)
    (hz : z ∈ poles D) :
    let n := D.natDegree
    ‖(A.map (algebraMap ℤ ℂ)).eval z‖ ≤ n * (2 : ℝ)^τ₁ * (2+2^τ)^(n-1) ∧
    n * (2 : ℝ)^τ₁ * (2+2^τ)^(n-1) ≤ n * (2 : ℝ)^(τ₁ + (n-1)*(τ+2)) := by
  intro n
  have hdeg : (A.map (algebraMap ℤ ℂ)).natDegree < n := by
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)]
    exact ha
  have hsize := cauchy_integer (ne_zero_of_natDegree_gt ha) hcD hz
  constructor
  · rw [eval_eq_sum_range' hdeg]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (2 : ℝ)^τ₁ * (2+2^τ)^(n-1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul, norm_pow]
        have hi' := Finset.mem_range.mp hi
        exact mul_le_mul (coeff_size hcA i)
          ((pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖z‖ ≤ 2+2^τ) _).trans
            (pow_le_pow_right₀ (by linarith [show (0 : ℝ) < 2^τ by positivity]) (by omega))) (by positivity) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  · rw [pow_add, pow_mul', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [size_bound τ]) _) (by positivity)

/-- At the prescribed iteration the two nonzero cases lie on opposite
sides of the entire interval [−3ε, 3ε], with equality allowed at an endpoint. -/
theorem newton_margin {a : IntegralInput} (hv : a.valid) (hn : 2 ≤ a.D.natDegree)
    (hs : (a.D.map (algebraMap ℤ ℂ)).Separable)
    (hcD : ∀ i, |a.D.coeff i| ≤ (2 : ℤ)^τ) (hcA : ∀ i, |a.A.coeff i| ≤ (2 : ℤ)^τ₁) :
    let n := a.D.natDegree
    let q := separationBits n τ τ₁
    let ε := 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ)
    let S := upperSum (poles a.D) (residue a.A a.D)
    let r := (approxSum (poles a.D) (residue a.A a.D) (steps n τ τ₁)).im
    (S = 0 ∧ |r| ≤ ε) ∨ (S.im ≤ -4*ε ∧ r ≤ -3*ε) ∨ (4*ε ≤ S.im ∧ 3*ε ≤ r) := by
  intro n q ε S r
  have hdeg : a.A.natDegree < a.D.natDegree := by
    rcases hv.1 with h|h
    · rw [h,natDegree_zero]; omega
    · omega
  have herr : |r - S.im| ≤ ε := by
    unfold r
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    exact (prop_convergence hn hs hv.2 hdeg hcD hcA).2 (2^q+2) (steps n τ τ₁)
      (Nat.le_add_left_of_le (by decide : 1 ≤ 2)) le_rfl
  rcases separation hn hs hdeg hcD hcA with hz|hg
  · exact Or.inl ⟨hz,by simpa only [show S = 0 from hz, Complex.zero_im, sub_zero] using herr⟩
  have he : S = (S.im : ℂ) * Complex.I := by
    have hr : S.re = 0 := (simple_poles_integral hv hs).1
    apply Complex.ext <;> simp [hr]
  have hm : ‖S‖ = |S.im| := by
    conv_lhs => rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hgap : 4*ε ≤ |S.im| := by
    rw [← hm]
    apply le_trans _ hg
    unfold ε
    rw [pow_add]
    change 4 * (1 / ((2 : ℝ) ^ (2 ^ q : ℕ) * 2^2)) ≤ 1 / 2 ^ (2 ^ q : ℕ)
    field_simp
    norm_num
  obtain ⟨hl,hu⟩ := abs_le.mp herr
  right
  rcases le_total S.im 0 with h|h
  · rw [abs_of_nonpos h] at hgap
    left; constructor <;> linarith only [hgap,hu]
  · rw [abs_of_nonneg h] at hgap
    right; constructor <;> linarith only [hgap,hl]

end PlanarHgas.Newton
