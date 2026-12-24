import PlanarHgas.SlpIntCost
import PlanarHgas.SlpMatrix
import PlanarHgas.QuotientGenerators
import PlanarHgas.QuotientPolynomial

/-! Gate bounds in the power basis of the Gaussian quotient. Each circuit
starts with the constant 1. The coefficients must also be constructed. -/

namespace PlanarHgas.Newton
open Slp Polynomial

def rootCost (τ : ℕ) := 4 * τ + 7
def productCost (r a b : ℕ) := r * (a+b+1+1)+1

/-- Cost for a specified entry of the matrix of multiplication by A.
We evaluate its n powers separately, sharing inside each power. -/
def polynomialCost (n τ τ₁ : ℕ) :=
  let r := 2*n
  let w := r*r*(1 + n * productCost r 0 (rootCost τ))
  n * (2*τ₁ + 2 + w + 1 + 1) + 1

variable {D A : ℤ[X]} {τ τ₁ : ℕ}

theorem root_cost (hn : 0 < D.natDegree) (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Entries ∅ (rootCost τ) (Algebra.leftMulMatrix b (AdjoinRoot.root g)) := by
  intro b g i j
  dsimp only [b,g]
  rcases gaussian_root_entry hn i j with h|h|⟨t,h⟩
  · rw [h]
    exact (Can.zero _).weaken (by unfold rootCost; omega)
  · rw [h]
    exact (Can.one _).weaken (by unfold rootCost; omega)
  · rw [h, ← Int.cast_neg]
    have hl : (D.leadingCoeff : ℚ) ≠ 0 := by
      exact_mod_cast leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
    have ht := Can.int ∅ (show |-(D.coeff t.val)| ≤ (2:ℤ)^τ by rw [abs_neg]; exact hc _)
    exact (ht.div (Can.int ∅ (hc D.natDegree)) hl).weaken (by unfold rootCost; omega)

theorem negI_cost (hn : 0 < D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Entries ∅ 2 (Algebra.leftMulMatrix b (AdjoinRoot.of g (-gaussianI))) := by
  intro b g i j
  dsimp only [b,g]
  rcases gaussian_negI_entry hn i j with h|h|h
  · rw [h]; exact (Can.zero _).weaken (by decide)
  · rw [h]; exact (Can.one _).weaken (by decide)
  · rw [h]; simpa using (Can.zero ∅).sub (Can.one ∅)

theorem half_cost (hn : 0 < D.natDegree) (S : Set ℚ) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Entries S 4 (Algebra.leftMulMatrix b (AdjoinRoot.of g (2 : gaussianRationals)⁻¹)) := by
  dsimp only
  rw [gaussian_half_matrix hn]
  have ht : Can S 1 2 := by simpa only [one_add_one_eq_two] using (Can.one S).add (Can.one S)
  exact Entries.smul ((Can.one S).div ht (by norm_num)) Entries.one

theorem polynomial_cost (hn : 0 < D.natDegree) (ha : A.natDegree < D.natDegree)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (hc' : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ₁) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Entries ∅ (polynomialCost D.natDegree τ τ₁)
      (Algebra.leftMulMatrix b (AdjoinRoot.mk g (A.map (algebraMap ℤ gaussianRationals)))) := by
  dsimp only
  rw [gaussian_polynomial_matrix hn A ha]
  unfold polynomialCost
  dsimp only
  refine (Entries.sum _ (n := 2*τ₁+2 + ((2*D.natDegree)*(2*D.natDegree) *
    (1 + D.natDegree * productCost (2*D.natDegree) 0 (rootCost τ))) + 1) ?_).weaken
    (by rw [Fintype.card_fin])
  intro i
  apply Entries.smul (Can.int ∅ (hc' i.val))
  have h := Entries.pow (root_cost hn hc) i.val
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h.weaken (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt.le) _))

end PlanarHgas.Newton
