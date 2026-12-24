import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final integer comparisons in the two reductions to PosSLP in Section 6. -/

namespace PlanarHgas

-- The threshold rejects the whole error interval around zero.
private theorem separated_pos {s r ε : ℝ} (hε : 0 < ε)
    (hsep : s = 0 ∨ 4 * ε ≤ |s|) (herr : |r - s| ≤ ε) :
    0 < s ↔ 2 * ε < r := by
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  constructor
  · intro hs
    have hgap := hsep.resolve_left hs.ne'
    rw [abs_of_pos hs] at hgap
    linarith
  · intro hr
    linarith

/-- Given the separation and error bounds on the imaginary parts, the
division-free integer query detects the strict sign in either orientation.
Multiplication by E M² preserves order even when M is negative. -/
theorem posSLP_sign_query {q : ℕ} {s : ℝ} {N M σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hM : M ≠ 0)
    (hsep : s = 0 ∨ 1 / (2 : ℝ) ^ (2 ^ q : ℕ) ≤ |s|)
    (herr : |(N : ℝ) / M - s| ≤ 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ)) :
    0 < (σ : ℝ) * s ↔ 0 < σ * 2 ^ (2 ^ q + 1 : ℕ) * N * M - M ^ 2 := by
  let ε := 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ)
  let E := (2 : ℝ) ^ (2 ^ q + 1 : ℕ)
  have hε : 0 < ε := by unfold ε; positivity
  have hE : 0 < E := by unfold E; positivity
  have hgap : 4 * ε = 1 / (2 : ℝ) ^ (2 ^ q : ℕ) := by
    unfold ε
    rw [pow_add]
    field_simp
    norm_num
  have hscale : E * (2 * ε) = 1 := by
    unfold E ε
    rw [pow_add, pow_add]
    field_simp
  have hunit : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsep' : (σ : ℝ) * s = 0 ∨ 4 * ε ≤ |(σ : ℝ) * s| := by
    rw [hgap, abs_mul, hunit, one_mul]
    exact hsep.imp_left (fun h => by rw [h, mul_zero])
  have herr' : |(σ : ℝ) * ((N : ℝ) / M) - (σ : ℝ) * s| ≤ ε := by
    rw [← mul_sub, abs_mul, hunit, one_mul]
    exact herr
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hmul := mul_pos hE (sq_pos_of_ne_zero hm)
  have hleft : E * (M : ℝ) ^ 2 * (2 * ε) = (M : ℝ) ^ 2 := by
    rw [mul_right_comm, hscale, one_mul]
  have hright : E * (M : ℝ) ^ 2 * (σ * ((N : ℝ) / M)) = σ * E * N * M := by
    calc
      _ = σ * E * ((N : ℝ) / M * M) * M := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hm]
  rw [separated_pos hε hsep' herr', ← mul_lt_mul_iff_right₀ hmul, hleft, hright, ← sub_pos]
  unfold E
  norm_cast

/-- The rational integral uses the negative orientation of the residue sum. -/
theorem intsign_query {q : ℕ} {s : ℝ} {N M : ℤ} (hM : M ≠ 0)
    (hsep : s = 0 ∨ 1 / (2 : ℝ) ^ (2 ^ q : ℕ) ≤ |s|)
    (herr : |(N : ℝ) / M - s| ≤ 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ)) :
    s < 0 ↔ 0 < -(2 : ℤ) ^ (2 ^ q + 1 : ℕ) * N * M - M ^ 2 := by
  simpa using posSLP_sign_query (σ := -1) (Or.inr rfl) hM hsep herr

end PlanarHgas
