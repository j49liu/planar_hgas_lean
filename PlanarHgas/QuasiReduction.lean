import PlanarHgas.QuasiRotation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Factorization, symmetry, and the change of variables in Section 8. -/

namespace PlanarHgas.Quasi

/-- A and B are the homogeneous forms denoted by P̃ and Q̃ in Lemma 8.4. -/
structure Reduction (p q d : ℕ) (P Q : Component) where
  A : Component
  B : Component
  hA : Homogeneous d A
  hB : Homogeneous d B
  first : ∀ x y, P x y = y ^ (p - 1) * A (x ^ q) (y ^ p)
  second : ∀ x y, Q x y = x ^ (q - 1) * B (x ^ q) (y ^ p)

variable {p q δ d n : ℕ} {P Q : Component}

/-- The same factorization applies in the nonrotating case whenever the
divisibility condition holds, as needed in the hardness reduction. -/
theorem reduction_of_degree (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hn : p + q + δ = p * q * n) : Nonempty (Reduction p q (n - 1) P Q) := by
  have hn' : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
  have he : ((p + q + δ : ℕ) : ℤ) = ↑(p * q * n) := by rw [hn]
  push_cast at he
  obtain ⟨A, hA, h₁⟩ := hP.factor_at (d := n - 1) hp hq hc hq
    (Nat.sub_lt hp one_pos) (by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one,
        Nat.cast_sub (show 1 ≤ p from hp), Nat.cast_sub hn']
      linarith only [he])
  obtain ⟨B, hB, h₂⟩ := hQ.factor_at (d := n - 1) hp hq hc
    (Nat.sub_lt hq one_pos) hp (by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one,
        Nat.cast_sub (show 1 ≤ q from hq), Nat.cast_sub hn']
      linarith only [he])
  exact ⟨⟨A, B, hA, hB, by simpa using h₁, by simpa using h₂⟩⟩

namespace Reduction

noncomputable section
variable (L : Reduction p q d P Q)

def G₁ (x y : ℝ) := q * L.A x y
def G₂ (x y : ℝ) := p * L.B x y
def Kcirc (x y : ℝ) := x * L.G₂ x y - y * L.G₁ x y
def Ncirc (x y : ℝ) := x * L.G₁ x y + y * L.G₂ x y

theorem homogeneous : Homogeneous d L.G₁ ∧ Homogeneous d L.G₂ := by
  constructor
  · simpa [Homogeneous, G₁] using L.hA.times 0 0 q
  · simpa [Homogeneous, G₂] using L.hB.times 0 0 p

theorem angular (hp : 0 < p) (hq : 0 < q) (x y : ℝ) :
    K p q P Q x y = L.Kcirc (x ^ q) (y ^ p) := by
  rw [K, L.first, L.second, Kcirc, G₁, G₂]
  linear_combination p * L.B (x ^ q) (y ^ p) * (pow_sub_one_mul hq.ne' x) -
    q * L.A (x ^ q) (y ^ p) * (pow_sub_one_mul hp.ne' y)

theorem radial (hp : 0 < p) (hq : 0 < q) (x y : ℝ) :
    N p q P Q x y = x ^ (q - 1) * y ^ (p - 1) * L.Ncirc (x ^ q) (y ^ p) := by
  rw [N, L.first, L.second, Ncirc, G₁, G₂, show 2 * q - 1 = q - 1 + q by omega,
    show 2 * p - 1 = p - 1 + p by omega, pow_add, pow_add]
  ring

theorem avoids_zero (hp : 0 < p) (hq : 0 < q) (hr : Rotating p q P Q)
    (X Y : ℝ) (hs : X ^ 2 + Y ^ 2 = 1) (hx : Even q → 0 ≤ X)
    (hy : Even p → 0 ≤ Y) : L.Kcirc X Y ≠ 0 := by
  obtain ⟨u, v, huv, rfl, rfl⟩ := (circle_image hp hq X Y).mpr ⟨hs, hx, hy⟩
  rw [← L.angular hp hq]
  exact hr u v huv

include L in
/-- The two reversing symmetries of Proposition 8.5. -/
theorem reversible :
    (Even q → 0 < q → ∀ x y, P (-x) y = P x y ∧ Q (-x) y = -Q x y) ∧
    (Even p → 0 < p → ∀ x y, P x (-y) = -P x y ∧ Q x (-y) = Q x y) := by
  constructor
  · intro he hq x y
    have ho := Nat.Even.sub_odd hq he odd_one
    simp only [L.first, L.second, he.neg_pow, ho.neg_pow, neg_mul, and_self]
  · intro he hp x y
    have ho := Nat.Even.sub_odd hp he odd_one
    simp only [L.first, L.second, he.neg_pow, ho.neg_pow, neg_mul, and_self]

theorem odd_rotating (hp : Odd p) (hq : Odd q) (hr : Rotating p q P Q)
    (X Y : ℝ) (hs : X ^ 2 + Y ^ 2 = 1) : L.Kcirc X Y ≠ 0 :=
  L.avoids_zero hp.pos hq.pos hr X Y hs
    (fun he => (Nat.not_even_iff_odd.mpr hq he).elim)
    (fun he => (Nat.not_even_iff_odd.mpr hp he).elim)

/-- Along a solution the derivative of Ψ is the reduced field times the
common factor, including at the axes. -/
theorem pushforward {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (P (x t) (y t)) t) (hy : HasDerivAt y (Q (x t) (y t)) t) :
    let ρ := x t ^ (q - 1) * y t ^ (p - 1)
    HasDerivAt (fun s => x s ^ q) (ρ * L.G₁ (x t ^ q) (y t ^ p)) t ∧
    HasDerivAt (fun s => y s ^ p) (ρ * L.G₂ (x t ^ q) (y t ^ p)) t := by
  dsimp only
  constructor
  · convert! hx.fun_pow q using 1
    rw [L.first, G₁]
    ring
  · convert! hy.fun_pow p using 1
    rw [L.second, G₂]
    ring

end
end Reduction

/-- Lemma 8.4. The reduced components have odd degree n−1, and the
angular polynomial is nonzero on the image of the weighted circle. -/
theorem rotating_form (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) :
    ∃ n : ℕ, p + q + δ = p * q * n ∧ Even n ∧ Odd (n - 1) ∧
      ∃ L : Reduction p q (n - 1) P Q,
        (∀ x y, K p q P Q x y = L.Kcirc (x ^ q) (y ^ p)) ∧
        (∀ x y, N p q P Q x y = x ^ (q - 1) * y ^ (p - 1) * L.Ncirc (x ^ q) (y ^ p)) ∧
        ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → (Even q → 0 ≤ X) → (Even p → 0 ≤ Y) →
          L.Kcirc X Y ≠ 0 := by
  obtain ⟨n, hn, he⟩ := rotating_degree hp hq hc hP hQ hr
  have hn' : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
  obtain ⟨L⟩ := reduction_of_degree hp hq hc hP hQ hn
  exact ⟨n, hn, he, Nat.Even.sub_odd hn' he odd_one, L, L.angular hp hq,
    L.radial hp hq, L.avoids_zero hp hq hr⟩

end PlanarHgas.Quasi
