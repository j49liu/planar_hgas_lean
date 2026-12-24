import PlanarHgas.SlpGenerators
import PlanarHgas.SlpFixedInverse
import PlanarHgas.QuotientOutput

/-! Polynomial gate count for the Newton approximation of Proposition 6.5.
The weighted pivot rule uses the current column without a search. The
bound counts gates, leaving the time to emit their descriptions open. -/

namespace PlanarHgas.Newton
open Slp Polynomial

def iterateCost (n τ k : ℕ) :=
  let r := 2*n
  r*r*(productCost r 2 (rootCost τ) + k * productCost r (0 + Fixed.inverseCost r + 1) 4)

/-- Includes a final copy into the last register and division by the leading coefficient. -/
def approxCost (n τ τ₁ k : ℕ) :=
  let r := 2*n
  let tail := productCost r (1 + iterateCost n τ k + 1) 4
  productCost r (polynomialCost n τ τ₁) tail + (2*τ+2) + 1 + 1

variable {D A : ℤ[X]} {τ τ₁ : ℕ}

private theorem inverse_eq {R : Type} [CommRing R] [Algebra ℚ R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ R)
    {x : R} (hx : IsUnit x) :
    Algebra.leftMulMatrix b (Ring.inverse x) = (Algebra.leftMulMatrix b x)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Ring.mul_inverse_cancel _ hx, map_one]

theorem iterate_cost (hn : 0 < D.natDegree)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (k : ℕ) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Entries ∅ (iterateCost D.natDegree τ k)
      (Algebra.leftMulMatrix b (quotientIterate g gaussianI k)) := by
  intro b g
  let r := Fintype.card (Fin 2 × Fin D.natDegree)
  have hr : r = 2 * D.natDegree := by simp [r]
  let M := fun l => Algebra.leftMulMatrix b (quotientIterate g gaussianI l)
  have h₀ : Entries ∅ (productCost r 2 (rootCost τ)) (M 0) := by
    unfold M
    rw [quotientIterate, map_mul]
    exact Entries.mul (negI_cost hn) (root_cost hn hc)
  have hstep (l : ℕ) (T : Set ℚ) (_ : ∅ ⊆ T) (h : ∀ i j, M l i j ∈ T) :
      Entries T (productCost r (0 + Fixed.inverseCost r + 1) 4) (M (l+1)) := by
    have hu : IsUnit (quotientIterate g gaussianI l) :=
      (quotientIterate_spec (i := gaussianI) rfl (gaussian_roots_nonreal hne) l).1
    have hd : (M l).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (hu.map (Algebra.leftMulMatrix b))).ne_zero
    have hv : Entries T (Fixed.inverseCost r) (M l)⁻¹ := Fixed.inv_entry hd h
    have hw : Entries T 0 (M l) := fun i j => Can.mem (h i j)
    unfold M
    rw [quotientIterate, map_mul, map_add, inverse_eq b hu]
    have hh := (hw.add hv).mul (half_cost hn T)
    unfold productCost
    exact hh
  unfold iterateCost
  dsimp only
  rw [← hr]
  exact Entries.iterate M h₀ hstep k

/-- A valid circuit computing exactly the imaginary part of the kth Newton sum. -/
theorem approximation_circuit (hn : 0 < D.natDegree) (ha : A.natDegree < D.natDegree)
    (hd : (D.map (algebraMap ℤ ℂ)).Separable)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (hc' : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ₁) (k : ℕ) :
    ∃ m ≤ approxCost D.natDegree τ τ₁ k, ∃ p : Circuit m, p.Valid ∧
      (p.output : ℝ) = (approxSum (poles D) (residue A D) k).im := by
  rw [approxSum_im_matrix hn A hd hne k]
  simp only [map_mul (Algebra.leftMulMatrix _), map_add (Algebra.leftMulMatrix _), map_one (Algebra.leftMulMatrix _)]
  have h := Entries.mul (polynomial_cost hn ha hc hc')
    ((Entries.one.add (iterate_cost hn hne hc k)).mul (half_cost hn ∅))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  have hl : (D.leadingCoeff : ℚ) ≠ 0 := by
    exact_mod_cast leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
  obtain ⟨m,hm,p,hp,he⟩ := ((h (1,⟨D.natDegree-1, by omega⟩) (0,⟨0,hn⟩)).div
    (Can.int ∅ (hc D.natDegree)) hl).circuit
  exact ⟨m,hm,p,hp,congrArg (fun x : ℚ => (x : ℝ)) he⟩

end PlanarHgas.Newton
