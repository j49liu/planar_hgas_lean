import PlanarHgas.IntegralQuery
import PlanarHgas.Separation

/-! Correctness of the precision and integer comparison in Section 6. -/
namespace PlanarHgas.Newton
open Polynomial

def steps (n τ τ₁ : ℕ) : ℕ :=
  p1 (sigma0 n τ) τ + 1 + Nat.clog 2 (2 ^ separationBits n τ τ₁ + 2 +
    p2 n (sigma0 n τ) τ τ₁ + Nat.clog 2 (2 * n))

private theorem norm_imaginary {z : ℂ} (hr : z.re = 0) : ‖z‖ = |z.im| := by
  have h : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hr]
  conv => lhs; rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

variable {a : IntegralInput} {τ τ₁ : ℕ}

/-- Both orientations of the sign query use the same integer fraction, so
testing both also detects equality. No precision hypothesis is needed. -/
theorem newton_query (hv : a.valid) (hn : 2 ≤ a.D.natDegree)
    (hs : (a.D.map (algebraMap ℤ ℂ)).Separable)
    (hcD : ∀ i, |a.D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |a.A.coeff i| ≤ (2 : ℤ) ^ τ₁)
    {N M : ℤ} (hM : M ≠ 0)
    (hf : (approxSum (poles a.D) (residue a.A a.D) (steps a.D.natDegree τ τ₁)).im =
      (N : ℝ) / M) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    let q := separationBits a.D.natDegree τ τ₁
    0 < (σ : ℝ) * a.value ↔ 0 < -σ * 2 ^ (2 ^ q + 1 : ℕ) * N * M - M ^ 2 := by
  intro q
  let k := steps a.D.natDegree τ τ₁
  let S := upperSum (poles a.D) (residue a.A a.D)
  let R := approxSum (poles a.D) (residue a.A a.D) k
  have hd : a.A.natDegree < a.D.natDegree := by
    rcases hv.1 with h|h
    · rw [h,natDegree_zero]; omega
    · omega
  obtain ⟨hr,he⟩ := simple_poles_integral hv hs
  have hsep : S.im = 0 ∨ 1 / (2 : ℝ) ^ (2 ^ q : ℕ) ≤ |S.im| := by
    rw [← norm_imaginary (z := S) hr]
    exact (separation hn hs hd hcD hcA).imp_left (fun h => by simp [S,h])
  have herr : |(N : ℝ) / M - S.im| ≤ 1 / (2 : ℝ) ^ (2 ^ q + 2 : ℕ) := by
    rw [← hf, ← Complex.sub_im]
    apply (Complex.abs_im_le_norm (R - S)).trans
    exact (prop_convergence hn hs hv.2 hd hcD hcA).2 (2 ^ q + 2) k (Nat.le_add_left_of_le (by decide : 1 ≤ 2)) le_rfl
  have hneg : -σ = 1 ∨ -σ = -1 := by omega
  rw [← posSLP_sign_query hneg hM hsep herr, he, Int.cast_neg]
  have heq : (σ : ℝ) * (-2 * Real.pi * S.im) = (2 * Real.pi) * (-(σ : ℝ) * S.im) := by ring
  rw [heq, mul_pos_iff_of_pos_left (by positivity)]

theorem intsign_newton (hv : a.valid) (hn : 2 ≤ a.D.natDegree)
    (hs : (a.D.map (algebraMap ℤ ℂ)).Separable)
    (hcD : ∀ i, |a.D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |a.A.coeff i| ≤ (2 : ℤ) ^ τ₁) :
    let n := a.D.natDegree
    let k := steps n τ τ₁
    let q := separationBits n τ τ₁
    ∃ N M : ℤ, M ≠ 0 ∧ (approxSum (poles a.D) (residue a.A a.D) k).im = (N : ℝ) / M ∧
      (a.accepts ↔ 0 < -(2 : ℤ) ^ (2 ^ q + 1 : ℕ) * N * M - M ^ 2) := by
  intro n k q
  obtain ⟨N,M,hM,hf⟩ := approxSum_im_fraction a.A hs hv.2 k
  refine ⟨N,M,hM,hf,?_⟩
  simpa [IntegralInput.accepts,hv] using newton_query hv hn hs hcD hcA hM hf (σ := 1) (Or.inl rfl)

end PlanarHgas.Newton
