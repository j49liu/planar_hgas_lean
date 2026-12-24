import PlanarHgas.QuasiParity

/-! Lifting a homogeneous field with prescribed weights, as used in Section 8. -/

namespace PlanarHgas.Quasi

variable {p q δ d : ℕ} {P Q : Component}

theorem Homogeneous.relabel (h : Homogeneous d P) (p q : ℕ) :
    Weight p q ↑(p * q * d) (fun x y => P (x ^ q) (y ^ p)) := by
  induction h with
  | zero => exact Weight.zero
  | monomial c i j he =>
    have hd : i + j = d := by simpa using Nat.cast_injective (R := ℤ) he
    simpa only [pow_mul] using (Weight.monomial (p := p) (q := q) (k := ↑(p * q * d))
      c (q * i) (p * j) (by rw [← hd]; push_cast; ring))
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Reduction.weights (L : Reduction p q d P Q) (hp : 0 < p) (hq : 0 < q)
    (he : p + q + δ = p * q * (d + 1)) :
    Weight p q ↑(p + δ) P ∧ Weight p q ↑(q + δ) Q := by
  have h₁ := (L.hA.relabel p q).times 0 (p - 1) 1
  have h₂ := (L.hB.relabel p q).times (q - 1) 0 1
  have he' : ((p + q + δ : ℕ) : ℤ) = ↑(p * q * (d + 1)) := by rw [he]
  push_cast at he'
  simp only [mul_zero, zero_add, add_zero, pow_zero, one_mul, mul_one] at h₁ h₂
  constructor
  · convert! h₁ using 1
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ p from hp), Nat.cast_one]
      linarith only [he']
    · exact funext fun x => funext fun y => L.first x y
  · convert! h₂ using 1
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq), Nat.cast_one]
      linarith only [he']
    · exact funext fun x => funext fun y => L.second x y

noncomputable def pullback₁ (p q : ℕ) (G : Component) (x y : ℝ) :=
  y ^ (p - 1) * (G (x ^ q) (y ^ p) / q)

noncomputable def pullback₂ (p q : ℕ) (G : Component) (x y : ℝ) :=
  x ^ (q - 1) * (G (x ^ q) (y ^ p) / p)

/-- The exponent relabelling has degree pq(d+1)−p−q, and its reduced
field is exactly the original homogeneous pair. -/
theorem pullback (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hP : Homogeneous d P) (hQ : Homogeneous d Q) :
    let δ := p * q * (d + 1) - (p + q)
    let A := pullback₁ p q P
    let B := pullback₂ p q Q
    p + q + δ = p * q * (d + 1) ∧
    Weight p q ↑(p + δ) A ∧ Weight p q ↑(q + δ) B ∧
    ∃ L : Reduction p q d A B, L.G₁ = P ∧ L.G₂ = Q := by
  intro δ A B
  have h₁ : p ≤ p * q := Nat.le_mul_of_pos_right _ hq
  have h₂ : q ≤ p * q := Nat.le_mul_of_pos_left _ hp
  have h₃ : p * q * 2 ≤ p * q * (d + 1) := Nat.mul_le_mul_left _ (by omega)
  have he : p + q + δ = p * q * (d + 1) := by unfold δ; omega
  have hscale {G : Component} (hG : Homogeneous d G) (r : ℝ) :
      Homogeneous d (fun x y => G x y / r) := by
    simpa [Homogeneous, div_eq_inv_mul] using hG.times 0 0 r⁻¹
  let L : Reduction p q d A B :=
    ⟨_, _, hscale hP q, hscale hQ p, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨ha, hb⟩ := L.weights hp hq he
  refine ⟨he, ha, hb, L, ?_, ?_⟩
  · funext x y
    exact mul_div_cancel₀ _ (by positivity : (q : ℝ) ≠ 0)
  · funext x y
    exact mul_div_cancel₀ _ (by positivity : (p : ℝ) ≠ 0)

end PlanarHgas.Quasi
