import PlanarHgas.IntegralDegree
import PlanarHgas.AlgebraicIntegral

/-! The middle binomial bound for the residue sum in Lemma 4.2,
including repeated roots and denominators of either sign. -/

namespace PlanarHgas

open Complex Polynomial

theorem rational_integral_degree {A D : ℚ[X]}
    (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    let J := ∫ t : ℝ, (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t
    IsAlgebraic ℚ (J / (2 * Real.pi)) ∧
    (minpoly ℚ (J / (2 * Real.pi))).natDegree ≤ D.natDegree.choose (D.natDegree / 2) := by
  intro J
  constructor
  · obtain ⟨s,β,hβ,he,_⟩ := integral_algebraic_sum h hne
    have eq : J / (2 * Real.pi) = -∑ z ∈ s, β z := by
      apply (div_eq_iff (by positivity : (2 : ℝ) * Real.pi ≠ 0)).mpr
      exact he.trans (by ring)
    rw [eq, ← mem_algebraicClosure_iff]
    exact neg_mem (sum_mem fun z hz => mem_algebraicClosure_iff.mpr (hβ z hz))
  · obtain ⟨B,b,hb,db,eB⟩ := clear_positive A
    obtain ⟨E,e,he,de,eE⟩ := clear_positive D
    let q : IntegralInput := ⟨C e * B, C b * E⟩
    have hbr : 0 < (b : ℝ) := by exact_mod_cast hb
    have her : 0 < (e : ℝ) := by exact_mod_cast he
    have hd : q.D.natDegree = D.natDegree := by
      change (C b * E).natDegree = _
      rw [natDegree_C_mul hb.ne',de]
    have hv : q.valid := by
      constructor
      · rcases h with ha | ha
        · left
          have hB : B = 0 := by
            apply (Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mp
            rw [eB,ha,Polynomial.map_zero,mul_zero]
          change C e * B = 0
          rw [hB,mul_zero]
        · right
          rw [hd]
          change (C e * B).natDegree + 2 ≤ _
          rw [natDegree_C_mul he.ne',db]
          exact ha
      · intro t
        change ((C b * E).map (algebraMap ℤ ℝ)).eval t ≠ 0
        rw [Polynomial.map_mul, Polynomial.map_C, eE, eval_mul, eval_mul, eval_C, eval_C]
        exact mul_ne_zero hbr.ne' (mul_ne_zero her.ne' (hne t))
    have hj : q.value = J := by
      unfold IntegralInput.value J
      congr 1
      funext t
      have cast (v : ℤ) : algebraMap ℤ ℝ v = (v : ℝ) := rfl
      simp only [q, IntegralInput.num, IntegralInput.den, Polynomial.map_mul, Polynomial.map_C,
        eB, eE, eval_mul, eval_C, cast, ← mul_assoc]
      rw [mul_comm (e : ℝ) (b : ℝ), mul_div_mul_left _ _ (mul_pos hbr her).ne']
    simpa only [hj,hd] using IntegralInput.degree_bound hv

/-- The real number iS is the integral divided by 2π. This statement
uses the same coefficients and multiplicities as the residue formula. -/
theorem rational_residue_degree {A D : ℚ[X]} {m : ℕ}
    (hd : D.natDegree = 2 * m) (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hne : ∀ t : ℝ, (D.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    let B := (D.map (algebraMap ℚ ℝ)).map ofRealHom
    ∃ c : ℂ → ℕ → ℂ, (∀ t : ℂ, B.eval t ≠ 0 →
      ((A.map (algebraMap ℚ ℝ)).map ofRealHom).eval t / B.eval t =
        ∑ z ∈ B.roots.toFinset, ∑ j ∈ Finset.range (B.rootMultiplicity z),
          c z j / (t-z)^(j+1)) ∧
      let S := ∑ z ∈ B.roots.toFinset with 0 < z.im, c z 0
      ∃ x : ℝ, (x : ℂ) = I * S ∧ IsAlgebraic ℚ x ∧
        (minpoly ℚ x).natDegree ≤ (2*m).choose m := by
  intro B
  let J := ∫ t : ℝ, (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t
  have gap : A.map (algebraMap ℚ ℝ) = 0 ∨
      (A.map (algebraMap ℚ ℝ)).natDegree + 2 ≤ (D.map (algebraMap ℚ ℝ)).natDegree := by
    rcases h with ha | ha
    · exact Or.inl (by simp [ha])
    · exact Or.inr (by simpa only [natDegree_map] using ha)
  obtain ⟨c,_,he,hi,_,_⟩ := residue_formula gap hne
  obtain ⟨ha,hdeg⟩ := rational_integral_degree h hne
  refine ⟨c,he,J / (2 * Real.pi),?_,ha,?_⟩
  · rw [ofReal_div, ofReal_mul, ofReal_ofNat]
    unfold J
    rw [hi, mul_assoc, mul_div_cancel_left₀ _ (by exact_mod_cast
      (by positivity : (2 : ℝ) * Real.pi ≠ 0))]
  · rw [hd, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hdeg
    exact hdeg

end PlanarHgas
