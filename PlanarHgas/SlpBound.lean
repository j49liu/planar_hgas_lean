import PlanarHgas.SlpApprox
import PlanarHgas.IntegralSlp
import PlanarHgas.NewtonSize

/-! A polynomial gate bound for the exact integer comparison on square-free
inputs. The parameters of the bound refer to the reduced coefficients. -/
namespace PlanarHgas.Newton
open Slp Polynomial

def rationalCost (n τ τ₁ : ℕ) :=
  approxCost n τ τ₁ (n * (τ + 2*n) + 4*n + 3*τ + τ₁ + 7)

def queryCost (n τ τ₁ : ℕ) :=
  4 * rationalCost n τ τ₁ + (4*n + τ + τ₁ + 1) + 7

theorem approximation_bound (n τ τ₁ : ℕ) :
    approxCost n τ τ₁ (steps n τ τ₁) ≤ rationalCost n τ τ₁ := by
  unfold rationalCost approxCost iterateCost productCost
  dsimp only
  gcongr
  exact steps_bound _ _ _

variable {a : IntegralInput} {τ τ₁ : ℕ}

/-- The circuit is an output of this theorem. Its gates generate the
specified approximation, and the two orientations of the integer test
use the same rational circuit. -/
theorem bounded_queries (hv : a.valid) (hn : 2 ≤ a.D.natDegree)
    (hs : (a.D.map (algebraMap ℤ ℂ)).Separable)
    (hcD : ∀ i, |a.D.coeff i| ≤ (2 : ℤ) ^ τ) (hcA : ∀ i, |a.A.coeff i| ≤ (2 : ℤ) ^ τ₁) :
    let n := a.D.natDegree
    let q := separationBits n τ τ₁
    ∃ m ≤ rationalCost n τ τ₁, ∃ p : Circuit m, p.Valid ∧
      (p.output : ℝ) = (approxSum (poles a.D) (residue a.A a.D) (steps n τ τ₁)).im ∧
      ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
        (p.query q (-σ)).gates ≤ queryCost n τ τ₁ ∧
        (0 < (σ : ℝ) * a.value ↔ (p.query q (-σ)).positive) := by
  intro n q
  have ha : a.A.natDegree < a.D.natDegree := by
    rcases hv.1 with h|h
    · rw [h,natDegree_zero]; omega
    · omega
  obtain ⟨m,hm,p,hp,he⟩ := approximation_circuit (by omega) ha hs hv.2 hcD hcA (steps n τ τ₁)
  have hb := hm.trans (approximation_bound n τ τ₁)
  refine ⟨m,hb,p,hp,he,fun σ hσ => ?_⟩
  obtain ⟨hsize,hiff⟩ := circuit_query hv hn hs hcD hcA p hp he hσ
  refine ⟨hsize.trans ?_,hiff⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hb) (separationBits_bound n τ τ₁)) le_rfl

/-- Record how the two tested programs were obtained. When the reduced
numerator vanishes the one-gate subtraction suffices in both directions. -/
def ReducedPrograms (a : IntegralInput) (τ τ₁ : ℕ) {b c : ℕ}
    (u : Program b) (v : Program c) : Prop :=
  a.valid ∧ (a.D.map (algebraMap ℤ ℂ)).Separable ∧
    (∀ i, |a.D.coeff i| ≤ (2 : ℤ)^τ) ∧ (∀ i, |a.A.coeff i| ≤ (2 : ℤ)^τ₁) ∧
    b ≤ queryCost a.D.natDegree τ τ₁ ∧ c ≤ queryCost a.D.natDegree τ τ₁ ∧
    (0 < a.value ↔ u.positive) ∧ (a.value < 0 ↔ v.positive) ∧
    (a.A = 0 ∨
     (2 ≤ a.D.natDegree ∧ ∃ m ≤ rationalCost a.D.natDegree τ τ₁, ∃ p : Circuit m,
       p.Valid ∧
       (p.output : ℝ) = (approxSum (poles a.D) (residue a.A a.D)
         (steps a.D.natDegree τ τ₁)).im ∧
       u.output = (p.query (separationBits a.D.natDegree τ τ₁) (-1)).output ∧
       v.output = (p.query (separationBits a.D.natDegree τ τ₁) 1).output))

theorem integral_programs (hv : a.valid) :
    ∃ r : IntegralInput, r.value = a.value ∧ r.D.natDegree ≤ a.D.natDegree ∧
      ∃ τ τ₁ b c, ∃ u : Program b, ∃ v : Program c, ReducedPrograms r τ τ₁ u v := by
  obtain ⟨r,hr,he,hs,hn,hle⟩ := IntegralInput.hermite hv
  obtain ⟨τ,hD⟩ := coeff_bits r.D
  obtain ⟨τ₁,hA⟩ := coeff_bits r.A
  refine ⟨r,he,hle,τ,τ₁,?_⟩
  rcases hn with hz | hn
  · let p : Program 1 := Program.one.step .sub 0 0
    have hv : r.value = 0 := by simp [IntegralInput.value,IntegralInput.num,hz]
    have hb : 1 ≤ queryCost r.D.natDegree τ τ₁ := by unfold queryCost; omega
    have hp : ¬ p.positive := by unfold Program.positive; decide
    exact ⟨1,1,p,p,hr,hs,hD,hA,hb,hb,by simp [hv,hp],by simp [hv,hp],Or.inl hz⟩
  · obtain ⟨m,hm,p,hp,he',hq⟩ := bounded_queries hr hn hs hD hA
    have hu := hq 1 (Or.inl rfl)
    have hw := hq (-1) (Or.inr rfl)
    simp only [Int.cast_one, Int.cast_neg, neg_neg, neg_mul, one_mul, neg_pos] at hu hw
    exact ⟨_,_,_,_,hr,hs,hD,hA,hu.1,hw.1,hu.2,hw.2,Or.inr ⟨hn,m,hm,p,hp,he',rfl,rfl⟩⟩

/-- Both orientations of one reduced integral give the three rotating
field tests. The gate bounds refer to the reduced integer pair r. -/
theorem bounded_field_queries {d : ℕ} (hd : 0 < d) (u v : Fin (d+1) → ℚ)
    (hne : ∀ θ, angular (dense d (fun i => (u i : ℝ))) (dense d (fun i => (v i : ℝ))) θ ≠ 0) :
    let P := dense d (fun i => (u i : ℝ))
    let Q := dense d (fun i => (v i : ℝ))
    let F := field P Q
    ∃ r : IntegralInput, turnIntegral P Q = -2 * r.value ∧
      ∃ τ τ₁ b c, ∃ f : Program b, ∃ g : Program c,
        ReducedPrograms r τ τ₁ f g ∧ (GAS F ↔ f.positive) ∧
        (Lyapunov F ↔ ¬ g.positive) ∧ (Centre F ↔ ¬ f.positive ∧ ¬ g.positive) := by
  intro P Q F
  obtain ⟨a,ha,ht,hg,hl,hc⟩ := field_to_integral hd u v hne
  obtain ⟨r,hr,_,τ,τ₁,b,c,f,g,h⟩ := integral_programs ha
  have ⟨_,_,_,_,_,_,hf,hg',_⟩ := h
  refine ⟨r,by rw [hr]; exact ht,τ,τ₁,b,c,f,g,h,?_,?_,?_⟩
  · exact hg.trans ((and_iff_right ha).trans (by rw [← hr]; exact hf))
  · exact hl.trans (by rw [← hg', hr, not_lt])
  · exact hc.trans (by rw [← hf, ← hg', hr, not_lt, not_lt, le_antisymm_iff])

end PlanarHgas.Newton
