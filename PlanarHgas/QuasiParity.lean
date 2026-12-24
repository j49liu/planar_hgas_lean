import PlanarHgas.QuasiIntegral

/-! Time reversal for even weights and the invariant-ray test for odd weights. -/

namespace PlanarHgas.Quasi

def Equation (P Q : Component) (x y : ℝ → ℝ) (t : ℝ) :=
  HasDerivAt x (P (x t) (y t)) t ∧ HasDerivAt y (Q (x t) (y t)) t

variable {p q d δ : ℕ} {P Q : Component} {x y : ℝ → ℝ} {t : ℝ}

/-- Reflection and time reversal preserve the differential equation. -/
theorem reverse_solution (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) (h : Equation P Q x y (-t)) :
    (Even q → Equation P Q (fun s => -x (-s)) (fun s => y (-s)) t) ∧
    (Even p → Equation P Q (fun s => x (-s)) (fun s => -y (-s)) t) := by
  obtain ⟨_, _, _, _, L, _⟩ := rotating_form hp hq hc hP hQ hr
  have dx := h.1.comp t (hasDerivAt_id' t).neg
  have dy := h.2.comp t (hasDerivAt_id' t).neg
  constructor
  · intro he
    obtain ⟨h₁, h₂⟩ := L.reversible.1 he hq (x (-t)) (y (-t))
    unfold Equation
    dsimp only
    rw [h₁, h₂]
    exact ⟨by simpa using dx.neg, by simpa using dy⟩
  · intro he
    obtain ⟨h₁, h₂⟩ := L.reversible.2 he hp (x (-t)) (y (-t))
    unfold Equation
    dsimp only
    rw [h₁, h₂]
    exact ⟨by simpa using dx, by simpa using dy.neg⟩

/-- For odd weights Ψ is a bijection between the two circles. -/
theorem odd_image (hp : Odd p) (hq : Odd q) (X Y : ℝ) (hs : X ^ 2 + Y ^ 2 = 1) :
    ∃! z : ℝ × ℝ, OnS p q z.1 z.2 ∧ z.1 ^ q = X ∧ z.2 ^ p = Y := by
  obtain ⟨u, v, huv, rfl, rfl⟩ := (circle_image hp.pos hq.pos X Y).mpr
    ⟨hs, fun he => (Nat.not_even_iff_odd.mpr hq he).elim,
      fun he => (Nat.not_even_iff_odd.mpr hp he).elim⟩
  exact ⟨(u, v), ⟨huv, rfl, rfl⟩, fun z h =>
    Prod.ext (hq.pow_injective h.2.1) (hp.pow_injective h.2.2)⟩

theorem factor_pos (hp : Odd p) (hq : Odd q) {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < u ^ (q - 1) * v ^ (p - 1) := by
  have h₁ := lt_of_le_of_ne (Nat.Odd.sub_odd hq odd_one |>.pow_nonneg u)
    (pow_ne_zero _ hu).symm
  have h₂ := lt_of_le_of_ne (Nat.Odd.sub_odd hp odd_one |>.pow_nonneg v)
    (pow_ne_zero _ hv).symm
  exact mul_pos h₁ h₂

namespace Reduction
variable (L : Reduction p q d P Q)

theorem rotating_iff (hp : Odd p) (hq : Odd q) :
    Rotating p q P Q ↔ ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → L.Kcirc X Y ≠ 0 := by
  refine ⟨L.odd_rotating hp hq, fun h u v hs => ?_⟩
  rw [L.angular hp.pos hq.pos]
  exact h _ _ (onS_iff.mp hs)

/-- The odd-weight reduction also preserves the invariant-ray signs
whenever the angular form has no zero on the axes. -/
theorem ray_test_iff (hp : Odd p) (hq : Odd q)
    (haxes : ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → L.Kcirc X Y = 0 → X ≠ 0 ∧ Y ≠ 0) :
    (∀ u v : ℝ, OnS p q u v → K p q P Q u v = 0 → N p q P Q u v < 0) ↔
    (∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → L.Kcirc X Y = 0 → L.Ncirc X Y < 0) := by
  have htest (u v : ℝ) (hs : OnS p q u v) (hz : L.Kcirc (u ^ q) (v ^ p) = 0) :
      N p q P Q u v < 0 ↔ L.Ncirc (u ^ q) (v ^ p) < 0 := by
    obtain ⟨hx, hy⟩ := haxes _ _ (onS_iff.mp hs) hz
    have hu : u ≠ 0 := fun he => hx (by rw [he, zero_pow hq.pos.ne'])
    have hv : v ≠ 0 := fun he => hy (by rw [he, zero_pow hp.pos.ne'])
    rw [L.radial hp.pos hq.pos]
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (factor_pos hp hq hu hv)
      (b := L.Ncirc (u ^ q) (v ^ p)) (c := 0))
  constructor
  · intro h X Y hs hz
    obtain ⟨⟨u, v⟩, ⟨huv, rfl, rfl⟩, _⟩ := odd_image hp hq X Y hs
    exact (htest u v huv hz).mp (h u v huv ((L.angular hp.pos hq.pos u v).trans hz))
  · intro h u v hs hz
    rw [L.angular hp.pos hq.pos] at hz
    exact (htest u v hs hz).mpr (h _ _ (onS_iff.mp hs) hz)

end Reduction
end PlanarHgas.Quasi
