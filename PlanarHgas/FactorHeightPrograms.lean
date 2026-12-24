import PlanarHgas.FactorHeightInput
import PlanarHgas.SlpBound

/-! Gate counts for the integer sign queries in terms of the original instance.
These counts cover the emitted straight-line programs. -/

namespace PlanarHgas

theorem FactorHeight.reducedBits_eq (n τ : ℕ) :
    FactorHeight.reducedBits n τ = 11*n^2 + 2*n*τ + 3*n + τ := by
  unfold FactorHeight.reducedBits FactorHeight.minorBits FactorHeight.entryBits
  ring

namespace Newton

open Slp Polynomial FactorHeight

/-- A polynomial in the original denominator degree and common coefficient bit bound. -/
def inputQueryCost (n τ : ℕ) := queryCost n (reducedBits n τ) (reducedBits n τ)

theorem queryCost_mono {m n τ τ₁ : ℕ} (h : m ≤ n) :
    queryCost m τ τ₁ ≤ queryCost n τ τ₁ := by
  unfold queryCost rationalCost approxCost polynomialCost iterateCost productCost Fixed.inverseCost
  dsimp only
  gcongr

private theorem reduced_programs_of_bounds {a : IntegralInput} {t : ℕ}
    (ha : a.valid) (hs : (a.D.map (algebraMap ℤ ℂ)).Separable)
    (hn : a.A = 0 ∨ 2 ≤ a.D.natDegree)
    (hD : ∀ i, |a.D.coeff i| ≤ (2 : ℤ)^t) (hA : ∀ i, |a.A.coeff i| ≤ (2 : ℤ)^t) :
    ∃ b c, ∃ u : Program b, ∃ v : Program c, ReducedPrograms a t t u v := by
  rcases hn with hz | hn
  · let p : Program 1 := Program.one.step .sub 0 0
    have hv : a.value = 0 := by simp [IntegralInput.value, IntegralInput.num, hz]
    have hb : 1 ≤ queryCost a.D.natDegree t t := by unfold queryCost; omega
    have hp : ¬ p.positive := by unfold Program.positive; decide
    exact ⟨1, 1, p, p, ha, hs, hD, hA, hb, hb, by simp [hv,hp], by simp [hv,hp], Or.inl hz⟩
  · obtain ⟨m, hm, p, hp, he, hq⟩ := bounded_queries ha hn hs hD hA
    have hu := hq 1 (Or.inl rfl)
    have hw := hq (-1) (Or.inr rfl)
    simp only [Int.cast_one, Int.cast_neg, neg_neg, neg_mul, one_mul, neg_pos] at hu hw
    exact ⟨_, _, _, _, ha, hs, hD, hA, hu.1, hw.1, hu.2, hw.2,
      Or.inr ⟨hn, m, hm, p, hp, he, rfl, rfl⟩⟩

/-- Both orientations are compiled from the same bounded Hermite representative.
The parameter τ bounds the original integer coefficients, before removing repeated poles. -/
theorem integral_programs_bits {a : IntegralInput} {τ : ℕ} (hv : a.valid)
    (ca : ∀ i, |a.A.coeff i| ≤ (2 : ℤ)^τ) (cd : ∀ i, |a.D.coeff i| ≤ (2 : ℤ)^τ) :
    let n := a.D.natDegree
    let t := reducedBits n τ
    ∃ r : IntegralInput, r.value = a.value ∧ r.D.natDegree ≤ n ∧
      ∃ b ≤ inputQueryCost n τ, ∃ c ≤ inputQueryCost n τ,
        ∃ u : Program b, ∃ v : Program c, ReducedPrograms r t t u v ∧
          (0 < a.value ↔ u.positive) ∧ (a.value < 0 ↔ v.positive) := by
  obtain ⟨r, hr, he, hs, hn, hle, hA, hD⟩ := IntegralInput.hermite_bits hv ca cd
  obtain ⟨b, c, u, v, h⟩ := reduced_programs_of_bounds hr hs hn hD hA
  have ⟨_, _, _, _, hb, hc, hu, hw, _⟩ := h
  exact ⟨r, he, hle, b, hb.trans (queryCost_mono hle), c, hc.trans (queryCost_mono hle),
    u, v, h, by rwa [← he], by rwa [← he]⟩

end Newton
end PlanarHgas
