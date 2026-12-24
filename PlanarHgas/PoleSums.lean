import PlanarHgas.PoleIntegral
import PlanarHgas.SymmetricIntegral

/-! The residue identity for a finite partial fraction expansion.
The degree gap enters through integrability and the zero sum of residues. -/
namespace PlanarHgas
open Complex MeasureTheory

theorem pole_symmetric {z : ℂ} (hz : z.im ≠ 0) (m : ℕ) :
    SymmetricIntegral (fun t : ℝ => (1 : ℂ) / ((t : ℂ) - z) ^ (m + 1))
      (if m = 0 then (if 0 < z.im then 1 else -1 : ℂ) * Real.pi * I else 0) := by
  refine ⟨continuous_const.div ((continuous_ofReal.sub continuous_const).pow _) ?_, pole_limit hz m⟩
  intro t
  apply pow_ne_zero
  intro h
  exact hz (by rw [← sub_eq_zero.mp h, ofReal_im])

private theorem one_pole {z : ℂ} (hz : z.im ≠ 0) {n : ℕ} (hn : 0 < n) (c : ℕ → ℂ) :
    SymmetricIntegral (fun t : ℝ => ∑ j ∈ Finset.range n, c j / ((t : ℂ) - z) ^ (j + 1))
      ((if 0 < z.im then 2 * c 0 else 0) * (Real.pi * I) - c 0 * (Real.pi * I)) := by
  let L (j : ℕ) := c j * (if j = 0 then (if 0 < z.im then 1 else -1 : ℂ) * Real.pi * I else 0)
  have h (j : ℕ) (_ : j ∈ Finset.range n) :
      SymmetricIntegral (fun t : ℝ => c j / ((t : ℂ) - z) ^ (j + 1)) (L j) := by
    exact ((pole_symmetric hz j).const_mul (c j)).congr (fun t => by rw [mul_one_div]) rfl
  refine (SymmetricIntegral.sum h).congr (fun _ => rfl) ?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn) (fun j _ hj => by simp [L, hj])]
  simp only [L, if_true]
  split_ifs <;> ring

/-- The coefficient at the simple pole is c i 0. The index type is
arbitrary, so coefficients from a splitting field can be used directly. -/
theorem integral_of_fractions {ι : Type*} (s : Finset ι) (z : ι → ℂ) (n : ι → ℕ)
    (c : ι → ℕ → ℂ) (hz : ∀ i ∈ s, (z i).im ≠ 0) (hn : ∀ i ∈ s, 0 < n i)
    (hs : ∑ i ∈ s, c i 0 = 0) {f : ℝ → ℝ} (hf : Integrable f)
    (he : ∀ t : ℝ, (f t : ℂ) =
      ∑ i ∈ s, ∑ j ∈ Finset.range (n i), c i j / ((t : ℂ) - z i) ^ (j+1)) :
    let S := ∑ i ∈ s with 0 < (z i).im, c i 0
    Complex.ofReal (∫ t, f t) = 2 * Real.pi * I * S ∧
    S.re = 0 ∧ (∫ t, f t) = -2 * Real.pi * S.im := by
  intro S
  have hp := SymmetricIntegral.sum (fun i hi => one_pole (hz i hi) (hn i hi) (c i))
  have eq : Complex.ofReal (∫ t, f t) = 2 * Real.pi * I * S := by
    apply SymmetricIntegral.ofReal hf
    refine hp.congr (fun t => (he t).symm) ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs, zero_mul, sub_zero,
      ← Finset.sum_filter, ← Finset.mul_sum]
    change 2 * S * _ = _
    ring
  refine ⟨eq, ?_, ?_⟩
  · have h := congrArg Complex.im eq
    simp [mul_re, mul_im] at h
    exact h
  · simpa [mul_re, mul_im] using congrArg Complex.re eq

end PlanarHgas
