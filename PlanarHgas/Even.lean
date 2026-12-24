import PlanarHgas.Flow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-! Even-degree planar fields and lines of equilibria (Remark 9.4). -/

namespace PlanarHgas

private theorem zeroOnSemicircle {K : ℝ × ℝ → ℝ} (hK : Continuous K)
    (hOdd : ∀ a b : ℝ, K (-a, -b) = -K (a, b)) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ K (a, b) = 0 := by
  let f (t : ℝ) := K (Real.cos t, Real.sin t)
  have hf : Continuous f := hK.comp (Real.continuous_cos.prodMk Real.continuous_sin)
  have hπ : f Real.pi = -f 0 := by simpa [f] using hOdd 1 0
  have hzero : (0 : ℝ) ∈ Set.uIcc (f 0) (f Real.pi) := by
    rw [hπ]
    rcases le_total (f 0) 0 with h | h
    · exact Set.mem_uIcc_of_le h (neg_nonneg.mpr h)
    · exact Set.mem_uIcc_of_ge (neg_nonpos.mpr h) h
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hf.continuousOn hzero
  exact ⟨Real.cos t, Real.sin t, Real.cos_sq_add_sin_sq t, ht⟩

/-- An even-degree homogeneous field with continuous angular form and no
expanding ray vanishes on a whole line through the origin. -/
theorem equilibriumLine_of_even_noExpandingRay {k : ℕ} {P Q : ℝ → ℝ → ℝ}
    (hEven : Even (k + 1))
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hK : Continuous (fun z : ℝ × ℝ => z.1 * Q z.1 z.2 - z.2 * P z.1 z.2))
    (hRay : ∀ a b c : ℝ, 0 < c → (a ≠ 0 ∨ b ≠ 0) →
      P a b = c * a → Q a b = c * b → False) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ s : ℝ, P (s * a) (s * b) = 0 ∧ Q (s * a) (s * b) = 0 := by
  have pEven (a b : ℝ) : P (-a) (-b) = P a b := by
    simpa only [neg_one_mul, hEven.neg_one_pow, one_mul] using hP (-1) a b
  have qEven (a b : ℝ) : Q (-a) (-b) = Q a b := by
    simpa only [neg_one_mul, hEven.neg_one_pow, one_mul] using hQ (-1) a b
  obtain ⟨a, b, hunit, hzero⟩ := zeroOnSemicircle hK (by
    intro a b
    dsimp only
    rw [pEven, qEven]
    ring)
  change a * Q a b - b * P a b = 0 at hzero
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      intro hb
      simp [ha, hb] at hunit
    · exact Or.inl ha
  -- At a unit zero of the angular form, the field is radial with coefficient c.
  let c := a * P a b + b * Q a b
  have hp : P a b = c * a := by
    dsimp only [c]
    linear_combination -(P a b) * hunit - b * hzero
  have hq : Q a b = c * b := by
    dsimp only [c]
    linear_combination -(Q a b) * hunit + a * hzero
  -- A negative radial coefficient at (a,b) gives a positive one at (-a,-b).
  have hc : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · apply False.elim
      apply hRay (-a) (-b) (-c) (neg_pos.mpr h)
      · simpa using hne
      · rw [pEven, neg_mul_neg, hp]
      · rw [qEven, neg_mul_neg, hq]
    · exact h
    · exact (hRay a b c h hne hp hq).elim
  refine ⟨a, b, hne, fun s => ?_⟩
  rw [hP s, hQ s, hp, hq, hc]
  simp

end PlanarHgas
