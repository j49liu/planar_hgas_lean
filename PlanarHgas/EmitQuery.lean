import PlanarHgas.EmitApprox
import PlanarHgas.EmitCompile
import PlanarHgas.IntegralSlp
import PlanarHgas.NewtonSize

/-! From dense coefficient slots of a square-free reduced input to a
specific integer straight-line program in either orientation. -/

namespace PlanarHgas.Slp.Emit
open Polynomial PlanarHgas.Newton

/-- The denominator coefficients come first. The output is a program
together with its number of gates. -/
def query (n τ τ₁ : ℕ) (d a : ℕ → ℤ) (σ : ℤ) : Σ m, Program m :=
  let p := approximation n τ τ₁ (steps n τ τ₁) d a
  compiledQuery p.code (separationBits n τ τ₁) (-σ)

def queryCost (n τ τ₁ : ℕ) : ℕ :=
  let k := n * (τ + 2*n) + 4*n + 3*τ + τ₁ + 7
  4 * approximationCost n τ τ₁ k + (4*n + τ + τ₁ + 1) + 7

variable {a : IntegralInput} {τ τ₁ : ℕ} {σ : ℤ}

theorem query_spec (hv : a.valid) (hn : 2 ≤ a.D.natDegree)
    (hs : (a.D.map (algebraMap ℤ ℂ)).Separable)
    (hcD : ∀ i, |a.D.coeff i| ≤ (2 : ℤ)^τ)
    (hcA : ∀ i, |a.A.coeff i| ≤ (2 : ℤ)^τ₁)
    (hσ : σ = 1 ∨ σ = -1) :
    let n := a.D.natDegree
    let p := query n τ τ₁ a.D.coeff a.A.coeff σ
    p.1 ≤ queryCost n τ τ₁ ∧ (0 < (σ : ℝ) * a.value ↔ p.2.positive) := by
  intro n p
  have ha : a.A.natDegree < a.D.natDegree := by
    rcases hv.1 with h|h
    · rw [h,natDegree_zero]; omega
    · omega
  let c := approximation n τ τ₁ (steps n τ τ₁) a.D.coeff a.A.coeff
  obtain ⟨hp,hsize,he⟩ := approximation_spec (by omega) ha hs hv.2 hcD hcA (steps n τ τ₁)
  obtain ⟨hg,hiff⟩ := circuit_query hv hn hs hcD hcA c.code hp he hσ
  have hb := hsize.trans (approximationCost_mono le_rfl le_rfl le_rfl (steps_bound n τ τ₁))
  rw [show p = ⟨_, c.code.query (separationBits n τ τ₁) (-σ)⟩ from
    compiledQuery_eq c.code _ _]
  exact ⟨hg.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hb)
    (separationBits_bound n τ τ₁)) le_rfl), hiff⟩

theorem queryCost_mono {n n' τ' τ₁' : ℕ}
    (hn : n ≤ n') (hτ : τ ≤ τ') (hτ₁ : τ₁ ≤ τ₁') :
    queryCost n τ τ₁ ≤ queryCost n' τ' τ₁' := by
  unfold queryCost
  dsimp only
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    exact approximationCost_mono hn hτ hτ₁ (by gcongr)
  · gcongr

end PlanarHgas.Slp.Emit
