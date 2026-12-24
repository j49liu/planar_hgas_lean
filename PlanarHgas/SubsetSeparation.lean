import PlanarHgas.SubsetPolynomial

/-! The three successive lower bounds in Lemma 6.6, for any nonzero subset sum. -/

namespace PlanarHgas.Newton
open Polynomial
open scoped Classical

variable {A D : ℤ[X]} {τ τ₁ : ℕ}

private theorem product_lower (hn : 0 < D.natDegree)
    (hs : (D.map (algebraMap ℤ ℂ)).Separable) (ha : A.natDegree < D.natDegree)
    {B : ℝ} (hb : 1 ≤ B) (hcap : ∀ T ⊆ poles D, ‖scaledSum A D T‖ ≤ B)
    {T : Finset ℂ} (hT : T ⊆ poles D) (hne : scaledSum A D T ≠ 0) :
    1 ≤ B ^ (2 ^ D.natDegree - 1 : ℕ) * ‖scaledSum A D T‖ := by
  let S := nonzeroSubsets A D
  have ht : T ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,hne⟩
  obtain ⟨u,hu,he⟩ := subset_product_integer hn hs ha
  have hu' : 1 ≤ ‖(u : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hu
  rw [he,norm_prod] at hu'
  simp only [norm_neg] at hu'
  rw [← S.prod_erase_mul _ ht] at hu'
  refine hu'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ ∏ _t ∈ S.erase T, B := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun t ht' => ?_
      exact hcap _ (Finset.mem_powerset.mp
        (Finset.mem_filter.mp (Finset.mem_erase.mp ht').2).1)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem ht]
      apply pow_le_pow_right₀ hb
      apply Nat.sub_le_sub_right
      exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powerset,poles_card hs])

/-- The first bound uses the exact Δ and n. The next two bounds use
only the bit parameters and the rounded value of q. -/
theorem subset_separation (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (ha : A.natDegree < D.natDegree)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ₁)
    {T : Finset ℂ} (hT : T ⊆ poles D) (hne : ∑ z ∈ T, residue A D z ≠ 0) :
    let n := D.natDegree
    let p := p2 n (sigma0 n τ) τ τ₁
    let B := (delta D : ℝ) * n * 2 ^ p
    let u := sumBits n τ τ₁
    let q := separationBits n τ τ₁
    (1 / ((delta D : ℝ) * B ^ (2 ^ n - 1 : ℕ)) ≤ ‖∑ z ∈ T, residue A D z‖) ∧
      (1 / (2 : ℝ) ^ ((2 ^ n : ℕ) * u) ≤ 1 / ((delta D : ℝ) * B ^ (2 ^ n - 1 : ℕ))) ∧
      (1 / (2 : ℝ) ^ (2 ^ q : ℕ) ≤ 1 / (2 : ℝ) ^ ((2 ^ n : ℕ) * u)) := by
  intro n p B u q
  have hpos := delta_pos (by omega : 0 < D.natDegree) hs
  have hδ : 1 ≤ (delta D : ℝ) := by exact_mod_cast (show 1 ≤ delta D by omega)
  have hδ' : (0 : ℝ) < delta D := by positivity
  have hnum : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from by unfold n; omega)
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hδ hnum) (one_le_pow₀ (by norm_num))
  have hbp := lt_of_lt_of_le zero_lt_one hb
  have hcap (U : Finset ℂ) (hU : U ⊆ poles D) : ‖scaledSum A D U‖ ≤ B := by
    have hcard : (U.card : ℝ) ≤ n := by
      exact_mod_cast ((Finset.card_le_card hU).trans_eq (poles_card hs))
    rw [scaledSum,norm_mul,Complex.norm_intCast,abs_of_pos hδ']
    unfold B
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hδ'.le
    calc
      _ ≤ ∑ _z ∈ U, (2 : ℝ)^p := Finset.sum_le_sum
        (fun z hz => integer_residue_bound hs ha hcD hcA z (hU hz))
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine ⟨?_,?_,?_⟩
  · have hp := product_lower (by omega) hs ha hb hcap hT
      (mul_ne_zero (Int.cast_ne_zero.mpr hpos.ne') hne)
    rw [scaledSum, norm_mul, Complex.norm_intCast, abs_of_pos hδ',
      ← mul_assoc, mul_comm _ (delta D : ℝ)] at hp
    exact (div_le_iff₀' (by positivity)).mpr hp
  · have hB : B ≤ 2 ^ u := by
      unfold u sumBits B
      rw [pow_add,pow_add]
      have hcl : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (delta_bound hn hs hcD) hcl (by positivity) (by positivity)) (by positivity)
    have hδB : (delta D : ℝ) ≤ B := by
      unfold B
      rw [mul_assoc]
      exact le_mul_of_one_le_right hδ'.le
        (one_le_mul_of_one_le_of_one_le hnum (one_le_pow₀ (by norm_num)))
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ B * B ^ (2 ^ n - 1 : ℕ) := mul_le_mul_of_nonneg_right hδB (by positivity)
      _ = B ^ (2 ^ n : ℕ) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_two_pow)]
      _ ≤ _ := by rw [pow_mul']; exact pow_le_pow_left₀ hbp.le hB _
  · apply one_div_le_one_div_of_le (by positivity)
    unfold q separationBits
    rw [pow_add]
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) u))

end PlanarHgas.Newton
