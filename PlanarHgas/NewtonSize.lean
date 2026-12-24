import PlanarHgas.NewtonQuery
import PlanarHgas.SlpQuery

/-! Explicit polynomial bounds on the number of squarings, Newton steps,
and gates for the integer coefficients of Section 6. -/

namespace PlanarHgas.Newton

open Slp Polynomial

theorem sigma0_bound (n τ : ℕ) : sigma0 n τ ≤ n * (τ + 2 * n) := by
  have h : Nat.clog 2 (n + 1) ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  unfold sigma0
  exact Nat.mul_le_mul_left _ (by omega)

theorem sumBits_bound (n τ τ₁ : ℕ) :
    sumBits n τ τ₁ ≤ (n + 1) ^ 3 * (τ + τ₁ + 2) := by
  have h : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    sumBits n τ τ₁ ≤ (n ^ 2 + 2 * n) * τ + n * n * (τ + 2) + n +
        (n + τ₁ + n * (τ + 2 + n * (τ + 2 * n))) := by
      unfold sumBits scaleBits p2
      have hs := sigma0_bound n τ
      gcongr <;> omega
    _ ≤ _ := by ring_nf; omega

/-- A linear bound on q, the number of squarings in the threshold. -/
theorem separationBits_bound (n τ τ₁ : ℕ) :
    separationBits n τ τ₁ ≤ 4 * n + τ + τ₁ + 1 := by
  have hp : (n + 1) ^ 3 * (τ + τ₁ + 2) ≤ 2 ^ (n * 3 + (τ + τ₁ + 1)) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self 3) Nat.lt_two_pow_self
  have h := Nat.clog_le_of_le_pow ((sumBits_bound n τ τ₁).trans hp)
  unfold separationBits
  omega

-- The outer logarithm in the iteration count has an argument of at most q+3 bits.
theorem precision_argument_bound (n τ τ₁ : ℕ) :
    let q := separationBits n τ τ₁
    2 ^ q + 2 + p2 n (sigma0 n τ) τ τ₁ + Nat.clog 2 (2 * n) ≤ 2 ^ (q + 2) := by
  intro q
  have hn : n + 1 ≤ 2 ^ q :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold q separationBits; omega))
  have hp : p2 n (sigma0 n τ) τ τ₁ ≤ 2 ^ q := by
    calc
      _ ≤ sumBits n τ τ₁ := Nat.le_add_left _ _
      _ ≤ 2 ^ Nat.clog 2 (sumBits n τ τ₁) := Nat.le_pow_clog (by decide) _
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hc : Nat.clog 2 (2 * n) ≤ 2 * n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  rw [pow_add]
  omega

/-- Quadratic upper bound on the prescribed iteration count. -/
theorem steps_bound (n τ τ₁ : ℕ) :
    steps n τ τ₁ ≤ n * (τ + 2 * n) + 4 * n + 3 * τ + τ₁ + 7 := by
  have h := Nat.clog_le_of_le_pow (precision_argument_bound n τ τ₁)
  have hs := sigma0_bound n τ
  have hq := separationBits_bound n τ τ₁
  unfold steps p1
  omega

theorem query_gates_bound {k : ℕ} (p : Program k) (i j : Fin (k + 1)) (σ : ℤ)
    (n τ τ₁ : ℕ) :
    (p.query i j (separationBits n τ τ₁) σ).gates ≤ k + 4 * n + τ + τ₁ + 8 := by
  rw [Program.query_gates, Program.gates]
  have := separationBits_bound n τ τ₁
  omega

theorem coefficient_width {x : ℤ} {τ : ℕ} (hx : |x| ≤ (2 : ℤ) ^ τ) :
    Program.width x ≤ τ + 1 := by
  have h : x.natAbs ≤ (2 : ℕ) ^ τ := by
    rw [← Int.natCast_natAbs] at hx
    exact_mod_cast hx
  unfold Program.width
  by_cases hz : x.natAbs = 0
  · simp [hz]
  have hu : x.natAbs < 2 ^ (τ + 1) :=
    h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self τ))
  exact (Nat.log2_lt hz).mpr hu

/-- Magnitude bits needed to write the integer argument of the final
ceiling logarithm, including the term 2^q. -/
theorem precision_argument_width (n τ τ₁ : ℕ) :
    let q := separationBits n τ τ₁
    let a : ℕ := 2 ^ q + 2 + p2 n (sigma0 n τ) τ τ₁ + Nat.clog 2 (2 * n)
    a.log2 + 1 ≤ 4 * n + τ + τ₁ + 4 := by
  intro q a
  have h : a ≤ 2 ^ (q + 2) := precision_argument_bound n τ τ₁
  have hp : a ≠ 0 := by unfold a; positivity
  have hw : a.log2 < q + 2 + 1 :=
    (Nat.log2_lt hp).mpr (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have hq : q ≤ 4 * n + τ + τ₁ + 1 := separationBits_bound n τ τ₁
  omega

theorem coefficient_gates {k τ : ℕ} (p : Program k) {x : ℤ} (hx : |x| ≤ (2 : ℤ) ^ τ) :
    (p.appendInt x).gates ≤ k + 2 * τ + 5 := by
  rw [Program.appendInt_gates, Program.gates]
  have := coefficient_width hx
  omega

/-- Total gate count after appending the first m coefficients of P. -/
def inputGates (k : ℕ) (P : ℤ[X]) : ℕ → ℕ
  | 0 => k
  | i + 1 => inputGates k P i + 2 * Program.width (P.coeff i) + 3

def loadCoefficients {k : ℕ} (p : Program k) (P : ℤ[X]) :
    (m : ℕ) → Program (inputGates k P m)
  | 0 => p
  | i + 1 => (loadCoefficients p P i).appendInt (P.coeff i)

theorem inputGates_bound {τ : ℕ} {P : ℤ[X]} (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ τ)
    (k m : ℕ) : inputGates k P m ≤ k + m * (2 * τ + 5) := by
  induction m with
  | zero => simp [inputGates]
  | succ i ih =>
    have := coefficient_width (hc i)
    rw [inputGates, Nat.succ_mul i (2 * τ + 5)]
    omega

/-- Previously available registers and every new coefficient remain
available simultaneously in the same program. -/
theorem loadCoefficients_values {k : ℕ} (p : Program k) (P : ℤ[X]) (m : ℕ) :
    let b := loadCoefficients p P m
    (∀ i, ∃ j, b.val j = p.val i) ∧ (∀ i < m, ∃ j, b.val j = P.coeff i) := by
  induction m with
  | zero => exact ⟨fun i => ⟨i, rfl⟩, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ i ih =>
    let a := loadCoefficients p P i
    have keep (j : Fin (inputGates k P i + 1)) :
        ∃ l, (loadCoefficients p P (i + 1)).val l = a.val j :=
      ⟨_, a.appendInt_old j (P.coeff i)⟩
    constructor
    · intro r
      obtain ⟨j, he⟩ := ih.1 r
      exact he ▸ keep j
    · intro r hr
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with h | rfl
      · obtain ⟨j, he⟩ := ih.2 r h
        exact he ▸ keep j
      · exact ⟨_, a.appendInt_output (P.coeff r)⟩

/-- Load the n+1 denominator slots and the n numerator slots of a proper
fraction, counting all supplied zeros as ordinary signed inputs. -/
theorem dense_input_bound {A D : ℤ[X]} {τ τ₁ : ℕ} (n : ℕ)
    (hcD : ∀ i, |D.coeff i| ≤ (2 : ℤ) ^ τ)
    (hcA : ∀ i, |A.coeff i| ≤ (2 : ℤ) ^ τ₁) :
    let b := loadCoefficients (loadCoefficients .one D (n+1)) A n
    b.gates ≤ (n + 1) * (2 * τ + 5) + n * (2 * τ₁ + 5) ∧
      (∀ i ≤ n, ∃ j, b.val j = D.coeff i) ∧ (∀ i < n, ∃ j, b.val j = A.coeff i) := by
  let p := loadCoefficients .one D (n+1)
  obtain ⟨hp, ha⟩ := loadCoefficients_values p A n
  refine ⟨?_, ?_, ha⟩
  · have hD := inputGates_bound hcD 0 (n+1)
    have hA := inputGates_bound hcA (inputGates 0 D (n+1)) n
    unfold Program.gates
    omega
  · intro i hi
    obtain ⟨j, hj⟩ := (loadCoefficients_values .one D (n+1)).2 i (Nat.lt_succ_of_le hi)
    obtain ⟨l, hl⟩ := hp j
    exact ⟨l, hl.trans hj⟩

end PlanarHgas.Newton
