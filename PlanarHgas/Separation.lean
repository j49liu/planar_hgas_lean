import PlanarHgas.SeparationOrbit
import PlanarHgas.ConvergenceSeparation

/-! The precision parameter q and the full separation alternative of Lemma 6.6. -/
namespace PlanarHgas.Newton
open Polynomial

def scaleBits (n τ : ℕ) := (n ^ 2 + 2 * n - 2) * τ + n * (n - 1) * (τ + 2)
def sumBits (n τ τ₁ : ℕ) :=
  scaleBits n τ + Nat.clog 2 n + p2 n (sigma0 n τ) τ τ₁
def separationBits (n τ τ₁ : ℕ) := n + Nat.clog 2 (sumBits n τ τ₁)

variable {A D : ℤ[X]} {τ τ₁ : ℕ}

theorem integer_residue_bound (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hdeg : A.natDegree < D.natDegree)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ₁)
    (z : ℂ) (hz : z ∈ poles D) :
    ‖residue A D z‖ ≤ (2 : ℝ) ^ p2 D.natDegree (sigma0 D.natDegree τ) τ τ₁ := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hl : 1 ≤ ‖(D.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
    have hd : D ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    rw [leadingCoeff_map_of_injective hi]
    change 1 ≤ ‖(D.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hd)
  have hg : (A.map (algebraMap ℤ ℂ)).natDegree < (D.map (algebraMap ℤ ℂ)).natDegree := by
    simpa only [natDegree_map_eq_of_injective hi] using hdeg
  have hz' := Multiset.mem_toFinset.mp hz
  have h := residue_bound (σ := sigma0 D.natDegree τ) hs hl hg (coeff_size hcA) hz'
    (root_size hs.ne_zero hl (coeff_size hcD) hz')
    (fun w hw hne => (root_separation hs hcD z hz w (Multiset.mem_toFinset.mpr hw) hne).le)
  rw [natDegree_map_eq_of_injective hi] at h
  exact h

theorem scaled_subset_bound (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hdeg : A.natDegree < D.natDegree)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ₁)
    (T : Finset ℂ) (hT : T ⊆ poles D) :
    ‖scale D * ∑ z ∈ T, residue A D z‖ ≤ (2 : ℝ) ^ sumBits D.natDegree τ τ₁ := by
  let n := D.natDegree
  let p := p2 n (sigma0 n τ) τ τ₁
  have hcard : (T.card : ℝ) ≤ 2 ^ Nat.clog 2 n := by
    have ht : T.card ≤ n := (Finset.card_le_card hT).trans_eq (poles_card hs)
    exact_mod_cast ht.trans (Nat.le_pow_clog (by decide : 1 < 2) n)
  rw [norm_mul, sumBits, pow_add, pow_add _ (scaleBits _ _), mul_assoc]
  refine mul_le_mul (scale_bound hn hs hcD) ?_ (norm_nonneg _) (by positivity)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _z ∈ T, (2 : ℝ) ^ p :=
      Finset.sum_le_sum (fun z hz => integer_residue_bound hs hdeg hcD hcA z (hT hz))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem separation (hn : 2 ≤ D.natDegree) (hs : (D.map (algebraMap ℤ ℂ)).Separable)
    (hdeg : A.natDegree < D.natDegree)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ₁) :
    let S := upperSum (poles D) (residue A D)
    S = 0 ∨ 1 / (2 : ℝ) ^ (2 ^ separationBits D.natDegree τ τ₁ : ℕ) ≤ ‖S‖ := by
  intro S
  by_cases h : S = 0
  · exact Or.inl h
  right
  let n := D.natDegree
  let u := sumBits n τ τ₁
  let B := (2 : ℝ) ^ u
  have hb : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hscale : ‖scale D‖ ≤ B := (scale_bound hn hs hcD).trans
    (pow_le_pow_right₀ (by norm_num) (show scaleBits n τ ≤ u by unfold u sumBits; omega))
  have hp := subset_product_bound hs hdeg hb (scaled_subset_bound hn hs hdeg hcD hcA) h
  rw [norm_mul, ← mul_assoc] at hp
  apply (div_le_iff₀' (by positivity)).mpr
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ B ^ (2 ^ n - 1 : ℕ) * B := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = B ^ (2 ^ n : ℕ) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow)]
    _ ≤ _ := by
      unfold B
      rw [← pow_mul, separationBits, pow_add, Nat.mul_comm u]
      exact pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) u))

end PlanarHgas.Newton
