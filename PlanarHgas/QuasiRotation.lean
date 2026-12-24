import PlanarHgas.QuasiResidues

/-! The weighted circle, its image, and the rotating case of Lemma 8.4. -/

namespace PlanarHgas.Quasi
open Real Set

def OnS (p q : ℕ) (x y : ℝ) := x ^ (2 * q) + y ^ (2 * p) = 1

noncomputable def K (p q : ℕ) (P Q : Component) (x y : ℝ) :=
  p * x * Q x y - q * y * P x y

noncomputable def N (p q : ℕ) (P Q : Component) (x y : ℝ) :=
  q * x ^ (2 * q - 1) * P x y + p * y ^ (2 * p - 1) * Q x y

def Rotating (p q : ℕ) (P Q : Component) :=
  ∀ x y, OnS p q x y → K p q P Q x y ≠ 0

variable {p q δ n : ℕ} {P Q : Component} {x y : ℝ}

theorem weight_K (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q) :
    Weight p q ↑(p + q + δ) (K p q P Q) := by
  have h₁ := hQ.times 1 0 p
  have h₂ := hP.times 0 1 (-(q : ℝ))
  simp only [mul_one, mul_zero, add_zero, zero_add, pow_one, pow_zero,
    ← Nat.cast_add, ← add_assoc, add_comm q p] at h₁ h₂
  convert! h₁.add h₂ using 1
  funext x y
  simp [K, sub_eq_add_neg]

theorem weight_N (hp : 0 < p) (hq : 0 < q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q) :
    Weight p q ↑(2 * p * q + δ) (N p q P Q) := by
  have h₁ := hP.times (2 * q - 1) 0 q
  have h₂ := hQ.times 0 (2 * p - 1) p
  have he₁ : p * (2 * q - 1) + (p + δ) = 2 * p * q + δ := by
    rw [← add_assoc, ← mul_add_one, Nat.sub_add_cancel (by omega)]
    ring
  have he₂ : q * (2 * p - 1) + (q + δ) = 2 * p * q + δ := by
    rw [← add_assoc, ← mul_add_one, Nat.sub_add_cancel (by omega)]
    ring
  simp only [mul_zero, add_zero, zero_add, pow_zero, mul_one, ← Nat.cast_add, he₁, he₂] at h₁ h₂
  exact h₁.add h₂

theorem onS_iff : OnS p q x y ↔ (x ^ q) ^ 2 + (y ^ p) ^ 2 = 1 := by
  rw [OnS, pow_mul', pow_mul' y]

private theorem pow_preimage {n : ℕ} (hn : 0 < n) (h : |x| ≤ 1)
    (hx : Even n → 0 ≤ x) : ∃ t : ℝ, t ^ n = x := by
  have hc : Continuous (fun t : ℝ => t ^ n) := continuous_id.pow n
  have hmem : |x| ∈ Icc ((0 : ℝ) ^ n) (1 ^ n) := by
    rw [zero_pow hn.ne', one_pow]
    exact ⟨abs_nonneg _, h⟩
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hmem
  change u ^ n = |x| at hu
  rcases le_or_gt 0 x with h₀ | h₀
  · exact ⟨u, hu.trans (abs_of_nonneg h₀)⟩
  · have ho := Nat.not_even_iff_odd.mp (fun he => h₀.not_ge (hx he))
    exact ⟨-u, by rw [ho.neg_pow, hu, abs_of_neg h₀, neg_neg]⟩

/-- The image of the weighted circle is the full unit circle for odd weights.
An even exponent restricts just the sign of the corresponding coordinate. -/
theorem circle_image (hp : 0 < p) (hq : 0 < q) (X Y : ℝ) :
    (∃ x y : ℝ, OnS p q x y ∧ x ^ q = X ∧ y ^ p = Y) ↔
    X ^ 2 + Y ^ 2 = 1 ∧ (Even q → 0 ≤ X) ∧ (Even p → 0 ≤ Y) := by
  constructor
  · rintro ⟨x, y, hs, rfl, rfl⟩
    exact ⟨onS_iff.mp hs, fun h => h.pow_nonneg x, fun h => h.pow_nonneg y⟩
  · rintro ⟨hs, hx, hy⟩
    obtain ⟨x, rfl⟩ := pow_preimage hq ((sq_le_one_iff_abs_le_one _).mp
      (by linarith [sq_nonneg Y])) hx
    obtain ⟨y, rfl⟩ := pow_preimage hp ((sq_le_one_iff_abs_le_one _).mp
      (by linarith [sq_nonneg (x ^ q)])) hy
    exact ⟨x, y, onS_iff.mpr hs, rfl, rfl⟩

private theorem antipodal_zero {f : ℝ → ℝ} (hc : Continuous f) (he : f π = -f 0) :
    ∃ t ∈ Icc 0 π, f t = 0 := by
  rcases le_total 0 (f 0) with h | h
  · exact intermediate_value_Icc' pi_pos.le hc.continuousOn ⟨by linarith, h⟩
  · exact intermediate_value_Icc pi_pos.le hc.continuousOn ⟨h, by linarith⟩

private theorem degree_even (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {g : Component} (hg : Homogeneous n g)
    (hne : ∀ x y, OnS p q x y → g (x ^ q) (y ^ p) ≠ 0) : Even n := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have hneg (x y : ℝ) : g (-x) (-y) = -g x y := by
    simpa only [neg_one_mul, ho.neg_one_pow] using Homogeneous.scale hg (-1) x y
  have havoid (X Y : ℝ) (hs : X ^ 2 + Y ^ 2 = 1)
      (hx : Even q → 0 ≤ X) (hy : Even p → 0 ≤ Y) : g X Y ≠ 0 := by
    obtain ⟨u, v, huv, rfl, rfl⟩ := (circle_image hp hq X Y).mpr ⟨hs, hx, hy⟩
    exact hne u v huv
  by_cases hq' : Even q
  · have hp' : ¬Even p := by
      intro hep
      have h := Nat.dvd_gcd (even_iff_two_dvd.mp hep) (even_iff_two_dvd.mp hq')
      rw [hc.gcd_eq_one] at h
      omega
    have hf : Continuous (fun t => g (sin t) (cos t)) :=
      hg.continuous.comp (continuous_sin.prodMk continuous_cos)
    obtain ⟨t, ht, hz⟩ := antipodal_zero hf (by simpa using hneg 0 1)
    exact havoid _ _ (sin_sq_add_cos_sq t) (fun _ => sin_nonneg_of_mem_Icc ht)
      (fun he => (hp' he).elim) hz
  · have hf : Continuous (fun t => g (cos t) (sin t)) :=
      hg.continuous.comp (continuous_cos.prodMk continuous_sin)
    obtain ⟨t, ht, hz⟩ := antipodal_zero hf (by simpa using hneg 1 0)
    exact havoid _ _ (cos_sq_add_sin_sq t) (fun he => (hq' he).elim)
      (fun _ => sin_nonneg_of_mem_Icc ht) hz

/-- Nonvanishing of K on the axes removes both monomial factors.
Nonvanishing on the remaining arc forces the degree to be even. -/
theorem rotating_degree (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) : ∃ n : ℕ, p + q + δ = p * q * n ∧ Even n := by
  obtain ⟨r, hk, _⟩ := residues hp hq hc ↑(p + q + δ)
  obtain ⟨g, hg, hd, hkg⟩ := (weight_K hP hQ).factor hp hq hc r.1.isLt r.2.isLt hk
  have hx := hr 0 1 (by simp [onS_iff, zero_pow hq.ne'])
  have hy := hr 1 0 (by simp [onS_iff, zero_pow hp.ne'])
  have hne : K p q P Q ≠ 0 := fun he => hx (by simp [he])
  have ha : r.1.val = 0 := by
    by_contra h
    exact hx (by rw [hkg, zero_pow h, zero_mul, zero_mul])
  have hb : r.2.val = 0 := by
    by_contra h
    exact hy (by rw [hkg, zero_pow h, mul_zero, zero_mul])
  specialize hd hne
  simp only [ha, hb, mul_zero, zero_add, Nat.cast_zero, pow_zero, one_mul] at hd hg hkg
  refine ⟨_, Nat.cast_injective (R := ℤ) hd, degree_even hp hq hc hg ?_⟩
  intro u v huv
  rw [← hkg]
  exact hr u v huv

end PlanarHgas.Quasi
