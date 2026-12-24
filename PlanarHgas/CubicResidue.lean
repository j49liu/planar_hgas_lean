import PlanarHgas.CubicCertificate

/-! Cartesian forms and the residue at the repeated pole in Section 4. -/
namespace PlanarHgas.CubicCertificate

open Polynomial Complex
noncomputable section

theorem lf_forms (x y : ℝ) :
    x * lfCubicP x y + y * lfCubicQ x y = 2 * (x^2+y^2) * (2*x^2-3*y^2) ∧
    x * lfCubicQ x y - y * lfCubicP x y = (x^2+y^2)^2 := by
  unfold lfCubicP lfCubicQ
  constructor <;> ring

theorem parameter_forms (a x y : ℝ) :
    x * parameterCubicP a x y + y * parameterCubicQ a x y = a * (x^2+y^2)^2 ∧
    x * parameterCubicQ a x y - y * parameterCubicP a x y = (x^2+y^2)^2 := by
  unfold parameterCubicP parameterCubicQ
  constructor <;> ring

theorem lf_rates (θ : ℝ) :
    radial lfCubicP lfCubicQ θ = 2 * (2 * Real.cos θ ^ 2 - 3 * Real.sin θ ^ 2) ∧
    angular lfCubicP lfCubicQ θ = 1 := by
  unfold radial angular
  rw [(lf_forms _ _).1, (lf_forms _ _).2, Real.cos_sq_add_sin_sq]
  simp

theorem parameter_rates (a θ : ℝ) :
    radial (parameterCubicP a) (parameterCubicQ a) θ = a ∧
    angular (parameterCubicP a) (parameterCubicQ a) θ = 1 := by
  unfold radial angular
  rw [(parameter_forms _ _ _).1, (parameter_forms _ _ _).2, Real.cos_sq_add_sin_sq]
  simp

theorem lf_numerator : A 4 (-6) = -6*X^4 - 2*X^2 + 4 := by
  apply Polynomial.funext
  intro t
  simp [A]
  ring

private theorem monic_D : D.Monic := by
  simpa [D] using (monic_X_pow_add_C (1 : ℝ) (by decide : 2 ≠ 0)).pow 3

theorem upper_poles :
    (D.map ofRealHom).roots.toFinset.filter (fun z => 0 < z.im) = {I} := by
  have hf : (X^2 + 1 : ℂ[X]) = (X - C I) * (X + C I) := by
    rw [mul_comm, ← sq_sub_sq, ← map_pow, I_sq, map_neg, map_one, sub_neg_eq_add]
  ext z
  rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots (monic_D.map ofRealHom).ne_zero,
    Finset.mem_singleton]
  simp only [IsRoot, D, Polynomial.map_pow, Polynomial.map_add, map_X, Polynomial.map_one,
    hf, eval_pow, eval_mul, eval_sub, eval_add, eval_C, eval_X, pow_eq_zero_iff (by decide : 3 ≠ 0),
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨he | he, hp⟩
    · exact he
    · norm_num [he] at hp
  · rintro rfl
    simp

/-- With any partial fraction convention as in the residue formula, the
upper sum consists of just the simple-pole coefficient at i. -/
theorem residue_at_i (a b : ℝ) {c : ℂ → ℕ → ℂ}
    (he : ∀ t : ℂ, (D.map ofRealHom).eval t ≠ 0 →
      ((A a b).map ofRealHom).eval t / (D.map ofRealHom).eval t =
        ∑ z ∈ (D.map ofRealHom).roots.toFinset,
          ∑ j ∈ Finset.range ((D.map ofRealHom).rootMultiplicity z), c z j / (t-z)^(j+1)) :
    c I 0 = -((a : ℂ)+b)*I/4 := by
  have hl := Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr monic_D.ne_zero)
  have hw : (W a b).natDegree < U.natDegree := upper.2.1.symm ▸ numerator_degree a b
  have ht := factor_top_residue hl upper.1 upper.2.2 hw denominator (numerator a b) he
  rw [upper_poles, Finset.sum_singleton, upper.2.1, show 3 - 1 = (2:ℕ) by decide, top] at ht
  exact ht.symm

theorem lf_residue :
    ∃ c : ℂ → ℕ → ℂ, (∀ t : ℂ, (D.map ofRealHom).eval t ≠ 0 →
      ((A 4 (-6)).map ofRealHom).eval t / (D.map ofRealHom).eval t =
        ∑ z ∈ (D.map ofRealHom).roots.toFinset,
          ∑ j ∈ Finset.range ((D.map ofRealHom).rootMultiplicity z), c z j / (t-z)^(j+1)) ∧
      c I 0 = I / 2 ∧
      (∑ z ∈ (D.map ofRealHom).roots.toFinset with 0 < z.im, c z 0) = I / 2 := by
  have hd : D.natDegree = 6 := by
    unfold D
    rw [natDegree_pow, natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  have ha : (A 4 (-6)).natDegree ≤ 4 := by
    rw [lf_numerator]
    compute_degree!
  have hn (t : ℝ) : D.eval t ≠ 0 := by simp [D]; positivity
  obtain ⟨c,_,he,_⟩ := residue_formula (A := A 4 (-6)) (Or.inr (by omega)) hn
  refine ⟨c,he,?_⟩
  rw [upper_poles, Finset.sum_singleton, residue_at_i _ _ he]
  push_cast
  constructor <;> ring

theorem lf_principal_part {z : ℂ} (hz : z ≠ I) :
    (W 4 (-6)).eval z / U.eval z = I / (2*(z-I)) - 5 / (2*(z-I)^2) := by
  have hn := sub_ne_zero.mpr hz
  simp only [W, U, eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  push_cast
  field_simp
  ring

end
end PlanarHgas.CubicCertificate
