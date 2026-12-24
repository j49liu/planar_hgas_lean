import PlanarHgas.IntegerField

/-! Characterization of the rotation integrals of rational homogeneous fields. -/
namespace PlanarHgas
open Polynomial MeasureTheory

private theorem rational_chart {d : ℕ} (a : Fin (d+1) → ℚ) :
    ∃ f : ℚ[X], f.map (algebraMap ℚ ℝ) = chartPoly d (fun i => (a i : ℝ)) := by
  refine ⟨∑ i, C (a i) * X^i.val, ?_⟩
  simp [chartPoly, Polynomial.map_sum]

private theorem sign_denominator {D : ℝ[X]} (hne : ∀ t : ℝ, D.eval t ≠ 0) (t : ℝ) :
    0 < (if 0 < D.eval 0 then 1 else -1 : ℝ) * D.eval t := by
  have hc : Continuous (fun u => D.eval u) := D.continuous
  split
  · rename_i h
    rw [one_mul]
    by_contra! hn
    obtain ⟨u, hu⟩ := intermediate_value_univ t 0 hc (show 0 ∈ Set.Icc _ _ from ⟨hn,h.le⟩)
    exact hne u hu
  · rename_i h
    rw [neg_one_mul, neg_pos]
    by_contra! hn
    obtain ⟨u, hu⟩ := intermediate_value_univ 0 t hc
      (show 0 ∈ Set.Icc _ _ from ⟨le_of_not_gt h,hn⟩)
    exact hne u hu

/-- Orient the denominator positively and absorb the orientation into
the tangent integral. This uses rational coefficients in arbitrary degree. -/
theorem rational_turn_realized {d : ℕ} (a b : Fin (d+1) → ℚ)
    (hne : ∀ θ, angular (dense d (fun i => (a i : ℝ))) (dense d (fun i => (b i : ℝ))) θ ≠ 0) :
    Realized (turnIntegral (dense d (fun i => (a i : ℝ))) (dense d (fun i => (b i : ℝ))) /
      (2 * Real.pi)) := by
  let f := fun i => (a i : ℝ)
  let g := fun i => (b i : ℝ)
  have ho : Odd d := d.even_or_odd.resolve_left fun he =>
    not_exists.mpr hne (dense_even_ray he f g)
  obtain ⟨_,_,hd,ha,hn,_,hi⟩ := dense_tangent ho f g hne
  obtain ⟨F,hf⟩ := rational_chart a
  obtain ⟨G,hg⟩ := rational_chart b
  let A := F + X * G
  let D := (1 + X^2) * (G - X * F)
  have hA : A.map (algebraMap ℚ ℝ) = polyA d f g := by
    simp only [A,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,hf,hg]; rfl
  have hD : D.map (algebraMap ℚ ℝ) = polyD d f g := by
    simp only [D,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,
      Polynomial.map_mul,Polynomial.map_X,hf,hg]; rfl
  let σ : ℚ := if 0 < (polyB d f g).eval 0 then 1 else -1
  have hσ : (σ : ℝ) = if 0 < (polyB d f g).eval 0 then 1 else -1 := by
    unfold σ
    split <;> simp
  have hnσ : σ ≠ 0 := by unfold σ; split <;> norm_num
  have hds : (C σ * D).map (algebraMap ℚ ℝ) = C (σ : ℝ) * polyD d f g := by
    rw [Polynomial.map_mul, Polynomial.map_C,hD]
    rfl
  refine ⟨A, C σ * D, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul hnσ, ← natDegree_map (algebraMap ℚ ℝ) (p := A),
      ← natDegree_map (algebraMap ℚ ℝ) (p := D), hA,hD,hd]
    omega
  · intro t
    rw [hds, eval_mul, eval_C, hσ]
    have he : (polyD d f g).eval 0 = (polyB d f g).eval 0 := by simp [polyD]
    rw [← he]
    exact sign_denominator hn t
  · have eq (t : ℝ) : (polyA d f g).eval t / ((σ : ℝ) * (polyD d f g).eval t) =
        (σ : ℝ) * ((polyA d f g).eval t / (polyD d f g).eval t) := by
      rw [hσ]
      split <;> simp [div_neg]
    change _ = Real.pi * (turnIntegral (dense d f) (dense d g) / (2 * Real.pi))
    simp_rw [hA, hds, eval_mul, eval_C, eq]
    rw [integral_const_mul, hi, hσ]
    field_simp

/-- Every algebraic number occurs as a normalized turn integral, already
for integer coefficients. Conversely every rational rotating field gives
an algebraic number. No fixed bound on the degree is imposed. -/
theorem turn_values (x : ℝ) :
    IsAlgebraic ℚ x ↔
      ∃ (d : ℕ) (_ : Odd d) (a b : Fin (d+1) → ℤ),
        let P := dense d (fun i => (a i : ℝ))
        let Q := dense d (fun i => (b i : ℝ))
        (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q = 2 * Real.pi * x := by
  constructor
  · intro hx
    obtain ⟨l,hl⟩ := exists_label hx
    let a : AlgSum := ⟨1,0,fun _ => 1,fun _ => l⟩
    have h : a.hasValue x := ⟨fun _ => x,fun _ => hl, by simp [a]⟩
    obtain ⟨d,ho,f,g,hr,he,_⟩ := algsum_to_field h
    exact ⟨d,ho,f,g,hr,he⟩
  · rintro ⟨d,_,a,b,hrot,he⟩
    have h := rational_turn_realized (fun i => (a i : ℚ)) (fun i => (b i : ℚ))
    simp only [Rat.cast_intCast] at h
    specialize h hrot
    rw [he, mul_div_cancel_left₀ _ (mul_pos zero_lt_two Real.pi_pos).ne'] at h
    exact (realized_iff_algebraic x).mp h

/-- For a rotating rational field the output has integral −I/2.
The three decisions use the same pair of integer polynomials. -/
theorem field_to_integral {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℚ)
    (hne : ∀ θ, angular (dense d (fun i => (a i : ℝ))) (dense d (fun i => (b i : ℝ))) θ ≠ 0) :
    let P := dense d (fun i => (a i : ℝ))
    let Q := dense d (fun i => (b i : ℝ))
    let F := field P Q
    ∃ q : IntegralInput, q.valid ∧ turnIntegral P Q = -2 * q.value ∧
      (GAS F ↔ q.accepts) ∧ (Lyapunov F ↔ 0 ≤ q.value) ∧ (Centre F ↔ q.value = 0) := by
  intro P Q F
  obtain ⟨A,D,hdeg,hn,he⟩ := ((rational_turn_realized a b hne).rat_mul (-1)).integer
  let q : IntegralInput := ⟨A,D⟩
  have hv : q.valid := ⟨Or.inr hdeg, fun t => (hn t).ne'⟩
  have eq : turnIntegral P Q = -2 * q.value := by
    change q.value = Real.pi * ((↑(-1 : ℚ) : ℝ) * (turnIntegral P Q / (2 * Real.pi))) at he
    rw [he]
    push_cast
    field_simp
  refine ⟨q,hv,eq,?_⟩
  rw [IntegralInput.accepts, and_iff_right hv]
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ k =>
    exact rotating_tests (dense_homogeneous _ _) (dense_homogeneous _ _)
      (dense_smooth _ _) (dense_smooth _ _) hne eq

end PlanarHgas
