import PlanarHgas.NewtonQuery
import PlanarHgas.SlpCompile
import PlanarHgas.HermiteInput
import PlanarHgas.TurnValues

/-! Linking the input integral to integer straight-line programs in both
orientations. The bound for a shared circuit is relative to its size. -/
namespace PlanarHgas.Newton
open Polynomial Slp

variable {a : IntegralInput} {τ τ₁ : ℕ}

/-- If a rational circuit computes the specified Newton iterate's imaginary
part, compiling it and appending the test uses at most 4m + q + 7 gates. -/
theorem circuit_query (hv : a.valid) (hn : 2 ≤ a.D.natDegree)
    (hs : (a.D.map (algebraMap ℤ ℂ)).Separable)
    (hcD : ∀ i, |a.D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |a.A.coeff i| ≤ (2 : ℤ) ^ τ₁)
    {m : ℕ} (p : Circuit m) (hp : p.Valid)
    (he : (p.output : ℝ) =
      (approxSum (poles a.D) (residue a.A a.D) (steps a.D.natDegree τ τ₁)).im)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    let q := separationBits a.D.natDegree τ τ₁
    (p.query q (-σ)).gates ≤ 4 * m + q + 7 ∧
      (0 < (σ : ℝ) * a.value ↔ (p.query q (-σ)).positive) := by
  intro q
  refine ⟨p.query_gates q (-σ), ?_⟩
  have hneg : -σ = 1 ∨ -σ = -1 := by omega
  obtain ⟨hM,hR⟩ := p.compile_correct hp (Fin.last m)
  unfold Circuit.output at he
  rw [← hR] at he
  push_cast at he
  rw [Circuit.query, Program.positive, Program.query_output _ _ _ _ hneg]
  exact newton_query hv hn hs hcD hcA hM he.symm hσ

/-- A second construction takes the fraction as literal integer data.
Its size depends on the bit lengths of N and M, which can be very large. -/
def fractionProgram (N M : ℤ) (q : ℕ) (σ : ℤ) :=
  let p := Program.one.appendInt N
  let v := p.appendInt M
  v.query (Program.keep (Fin.last _) (2 * Program.width M + 3)) (Fin.last _) q (-σ)

theorem fraction_output (N M : ℤ) (q : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (fractionProgram N M q σ).output =
      -σ * 2 ^ (2 ^ q + 1 : ℕ) * N * M - M ^ 2 := by
  have hneg : -σ = 1 ∨ -σ = -1 := by omega
  unfold fractionProgram
  dsimp only
  rw [Program.query_output _ _ _ _ hneg, Program.appendInt_old]
  have h := Program.appendInt_output Program.one N
  have g := Program.appendInt_output (Program.one.appendInt N) M
  unfold Program.output at h g
  rw [h,g]

/-- The integers come from a zero numerator or the specified Newton iterate. -/
def FractionData (a : IntegralInput) (N M : ℤ) (q : ℕ) : Prop :=
  M ≠ 0 ∧ ∃ p : IntegralInput, p.valid ∧ p.value = a.value ∧
    (p.D.map (algebraMap ℤ ℂ)).Separable ∧ p.D.natDegree ≤ a.D.natDegree ∧
    ((p.A = 0 ∧ N = 0 ∧ M = 1 ∧ q = 0) ∨
      (2 ≤ p.D.natDegree ∧ ∃ τ τ₁ : ℕ, (∀ i, |p.D.coeff i| ≤ (2 : ℤ) ^ τ) ∧
       (∀ i, |p.A.coeff i| ≤ (2 : ℤ) ^ τ₁) ∧ q = separationBits p.D.natDegree τ τ₁ ∧
       (approxSum (poles p.D) (residue p.A p.D) (steps p.D.natDegree τ τ₁)).im = (N : ℝ) / M))

theorem fraction_exists (hv : a.valid) : ∃ N M q, FractionData a N M q := by
  obtain ⟨p,hp,he,hs,hdeg,hle⟩ := IntegralInput.hermite hv
  rcases hdeg with h | h
  · exact ⟨0,1,0,one_ne_zero,p,hp,he,hs,hle,Or.inl ⟨h,rfl,rfl,rfl⟩⟩
  obtain ⟨τ,hcD⟩ := coeff_bits p.D
  obtain ⟨τ₁,hcA⟩ := coeff_bits p.A
  obtain ⟨N,M,hM,hf⟩ := approxSum_im_fraction p.A hs hp.2 (steps p.D.natDegree τ τ₁)
  exact ⟨N,M,_,hM,p,hp,he,hs,hle,Or.inr ⟨h,τ,τ₁,hcD,hcA,rfl,hf⟩⟩

theorem fraction_correct {N M : ℤ} {q : ℕ} (h : FractionData a N M q)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < (σ : ℝ) * a.value ↔ (fractionProgram N M q σ).positive := by
  obtain ⟨hM,p,hp,he,hs,_,h⟩ := h
  rw [Program.positive, fraction_output _ _ _ hσ, ← he]
  rcases h with ⟨hz,rfl,rfl,rfl⟩|⟨hn,τ,τ₁,hD,hA,rfl,hf⟩
  · have hv : p.value = 0 := by simp [IntegralInput.value, IntegralInput.num,hz]
    norm_num [hv]
  · exact newton_query hp hn hs hD hA hM hf hσ

/-- One Hermite reduction and one Newton fraction suffice for the three
decisions on a rotating rational field. -/
theorem field_queries {d : ℕ} (hd : 0 < d) (u v : Fin (d+1) → ℚ)
    (hne : ∀ θ, angular (dense d (fun i => (u i : ℝ))) (dense d (fun i => (v i : ℝ))) θ ≠ 0) :
    let P := dense d (fun i => (u i : ℝ))
    let Q := dense d (fun i => (v i : ℝ))
    let F := field P Q
    ∃ a : IntegralInput, a.valid ∧ turnIntegral P Q = -2 * a.value ∧
      ∃ N M q, FractionData a N M q ∧
        (GAS F ↔ (fractionProgram N M q 1).positive) ∧
        (Lyapunov F ↔ ¬ (fractionProgram N M q (-1)).positive) ∧
        (Centre F ↔ ¬ (fractionProgram N M q 1).positive ∧
          ¬ (fractionProgram N M q (-1)).positive) := by
  intro P Q F
  obtain ⟨a,ha,ht,hg,hl,hc⟩ := field_to_integral hd u v hne
  obtain ⟨N,M,q,h⟩ := fraction_exists ha
  have hpos := fraction_correct h (σ := 1) (Or.inl rfl)
  have hneg := fraction_correct h (σ := -1) (Or.inr rfl)
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, one_mul, neg_pos] at hpos hneg
  refine ⟨a,ha,ht,N,M,q,h,?_,?_,?_⟩
  · exact hg.trans ((and_iff_right ha).trans hpos)
  · exact hl.trans (by rw [← hneg, not_lt])
  · exact hc.trans (by rw [← hpos, ← hneg, not_lt, not_lt, le_antisymm_iff])

end PlanarHgas.Newton
