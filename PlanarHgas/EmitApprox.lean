import PlanarHgas.EmitNewton
import PlanarHgas.QuotientGenerators
import PlanarHgas.QuotientPolynomial
import PlanarHgas.QuotientOutput

/-! Emit the Newton approximation from coefficient slots. All executable
definitions use integer and index arithmetic. Gaussian quotient rings
appear only in correctness statements and proofs. -/

namespace PlanarHgas.Slp.Emit
open Polynomial PlanarHgas.Newton

abbrev Index (n : ℕ) := Fin 2 × Fin n

def order (n : ℕ) : Order (Index n) := (Order.fin 2).prod (Order.fin n)

def companion (n τ : ℕ) (d : ℕ → ℤ) : Gen (Wires (Index n)) :=
  table ((order n).prod (order n)).indices fun ij =>
    let a := ij.1
    let j := ij.2
    if j.1 = a.1 then
      if j.2.val + 1 = n then do
        let t ← integer τ (-(d a.2.val))
        let l ← integer τ (d n)
        gate .div t l
      else if j.2.val + 1 = a.2.val then pure 0 else zero
    else zero

def negISlot {n : ℕ} (a j : Index n) : ℤ :=
  if j.1 = 0 then (if (1,j.2) = a then -1 else 0)
  else (if (0,j.2) = a then 1 else 0)

def negI (n : ℕ) : Gen (Wires (Index n)) :=
  table ((order n).prod (order n)).indices fun ij => integer 0 (negISlot ij.1 ij.2)

def seed (n : ℕ) (R : Wires (Index n)) : Gen (Wires (Index n)) := do
  let J ← negI n
  product (order n) J R

variable {D A : ℤ[X]} {τ τ₁ : ℕ} {s : Bank}

theorem card_index (n : ℕ) : Fintype.card (Index n) = 2*n := by
  simp [Index]

theorem companion_spec (s : Bank) (hn : 0 < D.natDegree)
    (hc : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    let r := Fintype.card (Index D.natDegree)
    Writes s (companion D.natDegree τ D.coeff) (r*r*(4*τ+5))
      (Stores (Algebra.leftMulMatrix b (AdjoinRoot.root g))) := by
  dsimp only
  unfold companion
  apply matrix_spec
  intro a j t _
  dsimp only
  rw [gaussian_root_matrix hn]
  split
  · split
    · have hl : (D.leadingCoeff : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))
      rw [show 4*τ+5 = 2*τ+2+(2*τ+2+1) by omega]
      apply (integer_spec t (show |-(D.coeff a.2.val)| ≤ (2:ℤ)^τ by
        rw [abs_neg]; exact hc _)).bind
      intro z u _ hz
      apply (integer_spec u (hc D.natDegree)).bind
      intro l v hv hL
      rw [Int.cast_neg] at hz
      rw [coeff_natDegree] at hL
      exact div (hv.keep hz) hL hl
    · split
      · exact (Writes.use (one t)).weaken (by omega)
      · exact (zero_spec t).weaken (by omega)
  · exact (zero_spec t).weaken (by omega)

theorem negI_spec (s : Bank) (hn : 0 < D.natDegree) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    let r := Fintype.card (Index D.natDegree)
    Writes s (negI D.natDegree) (r*r*2)
      (Stores (Algebra.leftMulMatrix b (AdjoinRoot.of g (-gaussianI)))) := by
  dsimp only
  unfold negI
  apply matrix_spec
  intro a j t _
  have hs : |negISlot a j| ≤ (2:ℤ)^0 := by
    unfold negISlot
    split <;> split <;> norm_num
  have h := integer_spec t hs
  rw [gaussian_negI_matrix hn]
  simpa only [negISlot, apply_ite Int.cast, Int.cast_neg, Int.cast_one, Int.cast_zero] using h

private theorem inverse_eq {R : Type} [CommRing R] [Algebra ℚ R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ R)
    {x : R} (hx : IsUnit x) :
    Algebra.leftMulMatrix b (Ring.inverse x) = (Algebra.leftMulMatrix b x)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Ring.mul_inverse_cancel _ hx, map_one]

def iterate (n : ℕ) (R : Wires (Index n)) (k : ℕ) : Gen (Wires (Index n)) := do
  let M ← seed n R
  newton (order n) M k

def iterateCost (r k : ℕ) := r*r*2 + (productCost r + newtonCost r k)

theorem iterate_spec (hn : 0 < D.natDegree)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    {R : Wires (Index D.natDegree)} (k : ℕ) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    Stores (Algebra.leftMulMatrix b (AdjoinRoot.root g)) R s →
      Writes s (iterate D.natDegree R k) (iterateCost (Fintype.card (Index D.natDegree)) k)
        (Stores (Algebra.leftMulMatrix b (quotientIterate g gaussianI k))) := by
  intro b g hR
  let M (l : ℕ) := Algebra.leftMulMatrix b (quotientIterate g gaussianI l)
  have hu (l : ℕ) : IsUnit (quotientIterate g gaussianI l) :=
    (quotientIterate_spec (i := gaussianI) rfl (gaussian_roots_nonreal hne) l).1
  have hd (l : ℕ) : (M l).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp ((hu l).map (Algebra.leftMulMatrix b))).ne_zero
  have hs (l : ℕ) : M (l+1) = (1 / 2 : ℚ) • (M l + (M l)⁻¹) := by
    unfold M
    rw [quotientIterate, map_mul, map_add, inverse_eq b (hu l), gaussian_half_matrix hn,
      Matrix.mul_smul, Matrix.mul_one]
  unfold iterateCost
  rw [← Nat.add_assoc]
  apply Writes.bind (P := Stores (M 0))
  · unfold seed
    apply (negI_spec s hn).bind
    intro J t ht hJ
    unfold M
    rw [quotientIterate, map_mul]
    exact product_spec (order _) hJ (hR.mono ht)
  · intro W t _ hW
    exact newton_spec (order _) M hW hd hs k

private def body {n : ℕ} (hn : 0 < n) (τ τ₁ k : ℕ) (d a : ℕ → ℤ) : Gen ℕ := do
  let R ← companion n τ d
  let Y ← iterate n R k
  let P ← poly (order n) R n τ₁ a
  let I ← identity (Index n)
  let H ← average (order n) I Y
  let M ← product (order n) P H
  let l ← integer τ (d n)
  gate .div (M ((1, ⟨n-1, by omega⟩), (0, ⟨0,hn⟩))) l

private def bodyCost (r n τ τ₁ k : ℕ) :=
  r*r*(4*τ+5) + (iterateCost r k + (polyCost r n τ₁ +
    (1 + (averageCost r + (productCost r + (2*τ+2 + 1))))))

private theorem body_spec (hn : 0 < D.natDegree) (ha : A.natDegree < D.natDegree)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ₁)
    (k : ℕ) :
    let b := gaussianBasis (ne_zero_of_natDegree_gt hn)
    let g := D.map (algebraMap ℤ gaussianRationals)
    let x := AdjoinRoot.mk g (A.map (algebraMap ℤ gaussianRationals)) *
      ((1 + quotientIterate g gaussianI k) * AdjoinRoot.of g (2 : gaussianRationals)⁻¹)
    Writes start (body hn τ τ₁ k D.coeff A.coeff)
      (bodyCost (Fintype.card (Index D.natDegree)) D.natDegree τ τ₁ k)
      (value (Algebra.leftMulMatrix b x (1, ⟨D.natDegree-1, by omega⟩) (0, ⟨0,hn⟩) /
        (D.leadingCoeff : ℚ))) := by
  intro b g x
  let o := order D.natDegree
  unfold bodyCost
  apply (companion_spec start hn hcD).bind
  intro R t _ hR
  apply (iterate_spec hn hne k hR).bind
  intro Y u hu hY
  apply (poly_spec o (n := D.natDegree) (hR.mono hu) hcA).bind
  intro P v hv hP
  apply (identity_spec (ι := Index D.natDegree) v).bind
  intro I w hw hI
  apply (average_spec o hI (hY.mono (hv.trans hw))).bind
  intro H s₁ h₁ hH
  apply (product_spec o (hP.mono (hw.trans h₁)) hH).bind
  intro M s₂ _ hM
  apply (integer_spec s₂ (hcD D.natDegree)).bind
  intro l s₃ h₃ hl
  rw [coeff_natDegree] at hl
  have hne' : (D.leadingCoeff : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))
  unfold x
  rw [map_mul, map_mul, map_add, map_one, gaussian_polynomial_matrix hn A ha,
    gaussian_half_matrix hn, Matrix.mul_smul, Matrix.mul_one]
  exact div (h₃.keep (hM (1, ⟨D.natDegree-1, by omega⟩) (0, ⟨0,hn⟩))) hl hne'

/-- The two coefficient functions are indexed from degree zero. The
generator reads d through slot n and a through slot n−1. -/
def approximation (n τ τ₁ k : ℕ) (d a : ℕ → ℤ) : Bank :=
  if hn : 0 < n then finish (body hn τ τ₁ k d a) else start

def approximationCost (n τ τ₁ k : ℕ) := bodyCost (2*n) n τ τ₁ k + 1

theorem approximation_spec (hn : 0 < D.natDegree) (ha : A.natDegree < D.natDegree)
    (hd : (D.map (algebraMap ℤ ℂ)).Separable)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ)^τ) (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ)^τ₁)
    (k : ℕ) :
    let p := approximation D.natDegree τ τ₁ k D.coeff A.coeff
    p.code.Valid ∧ p.size ≤ approximationCost D.natDegree τ τ₁ k ∧
      (p.code.output : ℝ) = (approxSum (poles D) (residue A D) k).im := by
  have h := (body_spec hn ha hne hcD hcA k).finish_spec
  rw [card_index] at h
  dsimp only
  rw [approximation, dif_pos hn, approxSum_im_matrix hn A hd hne k]
  exact ⟨h.1, h.2.1, congrArg (fun q : ℚ => (q : ℝ)) h.2.2⟩

theorem approximationCost_mono {n n' τ τ' τ₁ τ₁' j k : ℕ}
    (hn : n ≤ n') (hτ : τ ≤ τ') (hτ₁ : τ₁ ≤ τ₁') (h : j ≤ k) :
    approximationCost n τ τ₁ j ≤ approximationCost n' τ' τ₁' k := by
  unfold approximationCost bodyCost iterateCost newtonCost Fixed.inverseCost
    polyCost productCost averageCost
  gcongr

end PlanarHgas.Slp.Emit
