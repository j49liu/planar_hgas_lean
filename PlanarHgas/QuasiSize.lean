import PlanarHgas.Quasi
import Mathlib.SetTheory.Cardinal.Finite

/-! Linear bounds on the degrees of the two residual forms of Section 8.
The length parameter need only dominate the number of slots for P. -/

namespace PlanarHgas.Quasi

variable {p q k δ L : ℕ} {P Q : Component}

/-- Even if a weight has no positions, the strict upper bound obtained
from the signed residual degree continues to hold. -/
theorem weight_lt_of_positions (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hL : Nat.card (Positions p q k) ≤ L) : k < p * q * (L + 1) := by
  obtain ⟨r, hr, _⟩ := residues hp hq hc k
  obtain ⟨⟨e⟩, h⟩ := positions_count hp hq hc r.1.isLt r.2.isLt hr
  rw [← Nat.card_congr e, Nat.card_fin] at hL
  have hu : (k : ℤ) < ↑(p*q : ℕ) * ↑(L + 1 : ℕ) :=
    h.trans_le (mul_le_mul_of_nonneg_left (by omega) (by positivity))
  exact_mod_cast hu

theorem delta_bound (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hL : Nat.card (Positions p q ↑(p + δ)) ≤ L) : δ < p * q * (L + 1) :=
  (Nat.le_add_left _ _).trans_lt (weight_lt_of_positions hp hq hc hL)

/-- Retaining the extra p in the input weight p+δ improves the angular
degree bound by one. -/
theorem degree_bounds (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hL : Nat.card (Positions p q ↑(p + δ)) ≤ L) :
    (p + q + δ) / (p*q) ≤ L + 1 ∧ (2*p*q + δ) / (p*q) ≤ L + 2 := by
  have hk := weight_lt_of_positions hp hq hc hL
  have hn := delta_bound hp hq hc hL
  have hq' := Nat.le_mul_of_pos_left q hp
  constructor
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hq), Nat.mul_comm _ (p*q), Nat.mul_succ]
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hq), Nat.mul_comm _ (p*q),
      Nat.mul_succ, Nat.mul_succ, Nat.mul_assoc 2 p q]
    omega

private theorem bounded_factor {f : Component} {B : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) (hf : Weight p q ↑k f) (hB : k / (p*q) ≤ B) :
    ∃ (a b d : ℕ) (g : Component), a < q ∧ b < p ∧ d ≤ k / (p*q) ∧ d ≤ B ∧
      Homogeneous d g ∧ ∀ x y, f x y = x ^ a * y ^ b * g (x ^ q) (y ^ p) := by
  obtain ⟨r, hr, _⟩ := residues hp hq hc k
  obtain ⟨g, hg, _, he⟩ := hf.factor hp hq hc r.1.isLt r.2.isLt hr
  let d := ((k : ℤ) - ↑(p * r.1.val + q * r.2.val : ℕ)).toNat / (p*q)
  have hd : d ≤ k / (p*q) := Nat.div_le_div_right (by omega)
  exact ⟨_, _, _, g, r.1.isLt, r.2.isLt, hd, hd.trans hB, hg, he⟩

/-- The angular residual has degree at most L+1. -/
theorem factor_K_bound (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hL : Nat.card (Positions p q ↑(p + δ)) ≤ L)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q) :
    ∃ (a b d : ℕ) (g : Component), a < q ∧ b < p ∧ d ≤ (p + q + δ) / (p*q) ∧ d ≤ L + 1 ∧
      Homogeneous d g ∧ ∀ x y, K p q P Q x y = x ^ a * y ^ b * g (x ^ q) (y ^ p) :=
  bounded_factor hp hq hc (weight_K hP hQ) (degree_bounds hp hq hc hL).1

/-- The radial residual has degree at most L+2. -/
theorem factor_N_bound (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hL : Nat.card (Positions p q ↑(p + δ)) ≤ L)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q) :
    ∃ (a b d : ℕ) (g : Component), a < q ∧ b < p ∧ d ≤ (2*p*q + δ) / (p*q) ∧ d ≤ L + 2 ∧
      Homogeneous d g ∧ ∀ x y, N p q P Q x y = x ^ a * y ^ b * g (x ^ q) (y ^ p) :=
  bounded_factor hp hq hc (weight_N hp hq hP hQ) (degree_bounds hp hq hc hL).2

/-- The homogeneous output degree in the rotating reduction. -/
theorem rotating_degree_bound (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hL : Nat.card (Positions p q ↑(p + δ)) ≤ L) :
    (p + q + δ) / (p*q) - 1 ≤ L :=
  Nat.sub_le_iff_le_add.mpr (degree_bounds hp hq hc hL).1

end PlanarHgas.Quasi
