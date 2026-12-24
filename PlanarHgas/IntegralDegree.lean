import PlanarHgas.HermiteInput
import PlanarHgas.IntegralQuery
import PlanarHgas.SeparationOrbit

/-! The central binomial bound for the integral divided by 2π. -/
namespace PlanarHgas
open Polynomial Newton
open scoped ComplexConjugate

theorem Newton.half_poles {D : ℤ[X]} (hD : D ≠ 0)
    (hr : ∀ t : ℝ, (D.map (algebraMap ℤ ℝ)).eval t ≠ 0) :
    (poles D).card = 2 * ((poles D).filter (fun z => 0 < z.im)).card := by
  let T := (poles D).filter (fun z => 0 < z.im)
  have he : (poles D).filter (fun z => ¬ 0 < z.im) = T.image (starRingEnd ℂ) := by
    ext z
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hz,hi⟩
      refine ⟨conj z, Finset.mem_filter.mpr ⟨poles_conj hD hz, ?_⟩, Complex.conj_conj z⟩
      rw [Complex.conj_im, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hi) (poles_nonreal hD hr hz)
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨hw,hp⟩ := Finset.mem_filter.mp hw
      exact ⟨poles_conj hD hw, by rw [Complex.conj_im]; linarith⟩
  have h := Finset.card_filter_add_card_filter_not (s := poles D) (fun z => 0 < z.im)
  rw [he, Finset.card_image_of_injective _ (starRingEnd ℂ).injective] at h
  rw [two_mul]
  exact h.symm

theorem IntegralInput.simple_degree {q : IntegralInput} (hv : q.valid)
    (hs : (q.D.map (algebraMap ℤ ℂ)).Separable) :
    (minpoly ℚ (q.value / (2 * Real.pi))).natDegree ≤
      q.D.natDegree.choose (q.D.natDegree / 2) := by
  let S := upperSum (poles q.D) (residue q.A q.D)
  obtain ⟨hz,hr,he⟩ := simple_poles_data hv hs
  have hd : q.D ≠ 0 := fun h => hv.2 0 (by simp [den,h])
  have h := upper_degree (half_poles hd hv.2) hz
  have heq : algebraMap ℝ ℂ (q.value / (2 * Real.pi)) = Complex.I * S := by
    change Complex.ofReal _ = _
    have he' : q.value / (2 * Real.pi) = -S.im := by
      apply (div_eq_iff (by positivity : (2 : ℝ) * Real.pi ≠ 0)).mpr
      rw [he]; unfold S; ring
    rw [he']
    apply Complex.ext <;> simp [S,hr]
  rw [← minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective, heq, ← poles_card hs]
  exact h

/-- Hermite reduction does not increase the degree, so the same bound
holds before removing repeated poles, including the zero integral. -/
theorem IntegralInput.degree_bound {q : IntegralInput} (hv : q.valid) :
    (minpoly ℚ (q.value / (2 * Real.pi))).natDegree ≤
      q.D.natDegree.choose (q.D.natDegree / 2) := by
  obtain ⟨p,hp,he,hs,_,hle⟩ := IntegralInput.hermite hv
  rw [← he]
  exact (simple_degree hp hs).trans
    ((Nat.choose_le_choose _ hle).trans (Nat.choose_le_middle _ _))

end PlanarHgas
