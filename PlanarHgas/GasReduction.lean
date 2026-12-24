import PlanarHgas.GasInput

/-! An executable transformation from rational homogeneous fields to
integer integrals. The sign convention is J = −I/2 in the rotating branch. -/

namespace PlanarHgas.GasInput
open DenseRat Sturm Polynomial MeasureTheory

def fixedPair (yes : Bool) := clearPair (if yes then [1] else []) [1,0,1]

theorem quadratic : poly [1,0,1] = 1 + X^2 := by simp [poly_cons,sq]

theorem fixed_spec (yes : Bool) :
    (pair (fixedPair yes)).valid ∧ ((pair (fixedPair yes)).accepts ↔ yes = true) := by
  have hv : (pair (fixedPair yes)).valid := by
    apply clearPair_valid
    · rw [quadratic, natDegree_add_eq_right_of_natDegree_lt (by simp)]
      cases yes <;> simp [poly_one]
    · rw [quadratic]
      intro t
      simp only [eval_add,eval_one,eval_pow,eval_X]
      positivity
  refine ⟨hv,?_⟩
  rw [IntegralInput.accepts,and_iff_right hv,fixedPair,clearPair_value,quadratic]
  cases yes
  · simp
  · simp [poly_one,integral_univ_inv_one_add_sq,Real.pi_pos]

variable {d : ℕ} (a b : Fin (d+1) → ℚ)

def rotatingPair (a b : Fin (d+1) → ℚ) :=
  let σ := if 0 < value (angularList a b) 0 then (1 : ℚ) else -1
  clearPair (scale (-σ) (radialList a b)) (mul [1,0,1] (angularList a b))

theorem rotating_spec (ho : Odd d) (hn : hasRay a b ≠ true) :
    let q := pair (rotatingPair a b)
    let P := dense d (realCoeffs a)
    let Q := dense d (realCoeffs b)
    q.valid ∧ (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q = -2 * q.value ∧
      (GAS (field P Q) ↔ q.accepts) := by
  intro q P Q
  have h : ¬ (dense d (realCoeffs a) 0 1 = 0 ∨
      ∃ t, (polyB d (realCoeffs a) (realCoeffs b)).eval t = 0) := mt (hasRay_spec a b).mpr hn
  simp only [polyB_eval] at h
  have hr : ∀ θ, angular P Q θ ≠ 0 :=
    not_exists.mp (mt (ray_chart ho (dense_homogeneous _ _) (dense_homogeneous _ _)).1.mp h)
  obtain ⟨_,_,hD,hA,hd,_,ht⟩ := dense_tangent ho (realCoeffs a) (realCoeffs b) hr
  let B := polyB d (realCoeffs a) (realCoeffs b)
  let σ := if 0 < B.eval 0 then (1 : ℝ) else -1
  have he : (↑(if 0 < value (angularList a b) 0 then 1 else -1 : ℚ) : ℝ) = σ := by
    have e := value_eq (angularList a b) 0
    rw [angularList_eq,Rat.cast_zero] at e
    simp [σ,B,← e]
    split <;> norm_num
  have hnσ : -σ ≠ 0 := by unfold σ; split <;> norm_num
  have hv : q.valid := by
    apply clearPair_valid
    · rw [poly_scale, Rat.cast_neg, he, natDegree_C_mul hnσ, radialList_eq,
        poly_mul,quadratic,angularList_eq, ← polyD, hD]
      exact Or.inr (by omega)
    · rw [poly_mul,quadratic,angularList_eq]
      exact hd
  have hval : q.value = ∫ t : ℝ, (-σ * (polyA d (realCoeffs a) (realCoeffs b)).eval t) /
      (polyD d (realCoeffs a) (realCoeffs b)).eval t := by
    unfold q rotatingPair
    dsimp only
    rw [clearPair_value,poly_scale,Rat.cast_neg,he,radialList_eq,poly_mul,quadratic,
      angularList_eq,← polyD]
    simp only [eval_mul, eval_C]
  refine ⟨hv,hr,?_,?_⟩
  · rw [hval]
    simp_rw [mul_div_assoc (-σ)]
    unfold P Q
    rw [integral_const_mul,ht]
    unfold σ B
    ring
  · rw [IntegralInput.accepts,and_iff_right hv,hval]
    exact gas_iff_chart_integral ho _ _ hr

/-- Even degrees and ray inputs map to fixed valid instances. -/
def reduce (a b : Fin (d+1) → ℚ) :=
  if Odd d then
    if hasRay a b then fixedPair (raysAttract a b) else rotatingPair a b
  else fixedPair false

theorem reduce_spec (hd : 0 < d) :
    (pair (reduce a b)).valid ∧
    (GAS (field (dense d (realCoeffs a)) (dense d (realCoeffs b))) ↔
      (pair (reduce a b)).accepts) := by
  rw [reduce]
  split
  · rename_i ho
    split
    · rename_i hh
      refine ⟨(fixed_spec _).1, ?_⟩
      have hr := (hasRay_spec a b).mp hh
      rw [(fixed_spec _).2, dense_gas_iff_arithmetic hd, arithmeticTest]
      simp only [and_iff_right ho, hr,true_and,not_true_eq_false,false_and,or_false,raysAttract_spec]
    · rename_i hh
      obtain ⟨hv,_,_,he⟩ := rotating_spec a b ho hh
      exact ⟨hv,he⟩
  · rename_i he
    refine ⟨(fixed_spec _).1, ?_⟩
    rw [(fixed_spec _).2]
    exact iff_of_false (dense_even_not_gas hd (d.even_or_odd.resolve_right he) _ _) (by decide)

end PlanarHgas.GasInput
