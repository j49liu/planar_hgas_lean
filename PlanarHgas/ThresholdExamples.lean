import PlanarHgas.IntegerField
import PlanarHgas.SsrDirect

/-! The square-root and quintic threshold comparisons in Section 7. -/

namespace PlanarHgas
open Real Polynomial Set

noncomputable section

def sqrtTwoQ (x y : ℝ) := 2*x^2 + y^2
def sqrtTwoP (k x y : ℝ) := 2*(x^2+y^2) - k*sqrtTwoQ x y
def sqrtTwoField (k : ℝ) := field (spinX (sqrtTwoP k) sqrtTwoQ) (spinY (sqrtTwoP k) sqrtTwoQ)

/-- The exact turn and GAS threshold of the cubic family. -/
theorem sqrt_two_threshold (k : ℝ) :
    turnIntegral (spinX (sqrtTwoP k) sqrtTwoQ) (spinY (sqrtTwoP k) sqrtTwoQ) =
      2*π*(√2-k) ∧ (GAS (sqrtTwoField k) ↔ √2 < k) := by
  let s : Finset ℕ := {0}
  let a (_ : ℕ) : ℝ := 2
  let c (_ : ℕ) : ℝ := 1
  have hp : ssrP s (-k) c a = sqrtTwoP k := by
    funext x y
    simp [ssrP,ssrQ,s,c,a,sqrtTwoP,sqrtTwoQ]
    ring
  have hq : ssrQ s a = sqrtTwoQ := by
    funext x y
    simp [ssrQ,s,a,sqrtTwoQ]
  have h := (ssr_direct s (-k) c a (by intro i _; norm_num [a])).2
  simp only [ssrX,ssrY,hp,hq] at h
  simpa only [sqrtTwoField,s,a,c,Finset.sum_singleton,one_mul,neg_add_eq_sub,
    sub_neg_eq_add,sub_neg] using h

theorem sqrt_two_comparisons : GAS (sqrtTwoField (3/2)) ∧ ¬ GAS (sqrtTwoField (7/5)) := by
  rw [(sqrt_two_threshold _).2, (sqrt_two_threshold _).2]
  exact ⟨(Real.sqrt_lt' (by norm_num)).mpr (by norm_num),
    (Real.lt_sqrt_of_sq_lt (by norm_num : (7/5:ℝ)^2 < 2)).not_gt⟩

def quinticLabel : RootLabel := ⟨X^5 - X + 1, -13/10, -1⟩

def quinticValue (x : ℝ) := x^5 - x + 1

theorem quintic_test_values :
    quinticValue (-6/5) = -901/3125 ∧ quinticValue (-7/6) = 41/7776 := by norm_num [quinticValue]

private theorem increasing : StrictMonoOn quinticValue (Iio (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio _) (by unfold quinticValue; fun_prop)
  intro x hx
  have h : x < -1 := mem_Iio.mp (interior_subset hx)
  have hd := (((hasDerivAt_id' x).fun_pow 5).fun_sub (hasDerivAt_id' x)).add_const (1 : ℝ)
  unfold quinticValue
  rw [hd.deriv]
  norm_num
  have he : 1 < x^2 := by nlinarith
  nlinarith [sq_nonneg (x^2-1)]

/-- The interval in the manuscript isolates a root. The two comparison
points give a tighter bracket around that same root. -/
theorem quintic_label :
    ∃ α : ℝ, quinticLabel.represents α ∧ α + 7/6 < 0 ∧ 0 < α + 6/5 := by
  have hc : Continuous quinticValue := by unfold quinticValue; fun_prop
  have hz : (0 : ℝ) ∈ Ioo (quinticValue (-6/5)) (quinticValue (-7/6)) := by
    rw [quintic_test_values.1,quintic_test_values.2]
    constructor <;> norm_num
  obtain ⟨α,⟨hl,hu⟩,ha⟩ := intermediate_value_Ioo (by norm_num : (-6/5:ℝ) ≤ -7/6)
    hc.continuousOn hz
  have hm : α ∈ Ioo (-13/10) (-1) := by constructor <;> linarith
  refine ⟨α,?_,by linarith,by linarith⟩
  unfold RootLabel.represents
  norm_num [quinticLabel]
  refine ⟨⟨by linarith,hm.2⟩,ha,fun y _ hy he => ?_⟩
  exact increasing.injOn hy hm.2 (he.trans ha.symm)

theorem quintic_unique_real_root : ∃! α : ℝ, quinticValue α = 0 := by
  obtain ⟨α,ha,hl,_⟩ := quintic_label
  have hz : quinticValue α = 0 := by
    simpa [quinticLabel,quinticValue] using ha.2.2.2.1
  refine ⟨α,hz,fun x hx => ?_⟩
  apply increasing.injOn _ (show α < -1 by linarith) (hx.trans hz.symm)
  change x < -1
  by_contra! h
  unfold quinticValue at hx
  rcases le_or_gt x 0 with h₀ | h₀
  · have he := pow_le_of_le_one (neg_nonneg.mpr h₀) (by linarith) (by decide : 5 ≠ 0)
    linarith
  rcases lt_or_ge x 1 with h₁ | h₁
  · linarith [pow_nonneg h₀.le 5]
  · linarith [pow_le_pow_right₀ h₁ (by decide : 1 ≤ 5)]

def quinticSum (b : ℚ) : AlgSum := ⟨1,b,fun _ => 1,fun _ => quinticLabel⟩

theorem quintic_value {α : ℝ} (h : quinticLabel.represents α) (b : ℚ) :
    (quinticSum b).hasValue (α+b) := by
  refine ⟨fun _ => α,fun _ => h,?_⟩
  simp [quinticSum,add_comm]

theorem quintic_comparisons :
    (quinticSum (7/6)).accepts ∧ ¬ (quinticSum (6/5)).accepts := by
  obtain ⟨α,ha,hl,hu⟩ := quintic_label
  rw [AlgSum.accepts_iff (quintic_value ha _), AlgSum.accepts_iff (quintic_value ha _)]
  push_cast
  exact ⟨hl,hu.not_gt⟩

theorem quintic_degree : quinticLabel.poly.natDegree = 5 := by
  change (X^5 - X + 1 : ℤ[X]).natDegree = 5
  have h : (X^5 - X : ℤ[X]).natDegree = 5 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp)]
    simp
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp [h]),h]

/-- Integer forms with the specified normalized turn and GAS decision. -/
def ThresholdField (x : ℝ) (yes : Prop) : Prop :=
  ∃ (d : ℕ) (_ : Odd d) (_ : d ≤ 17) (a b : Fin (d+1) → ℤ),
    let P := dense d (fun i => (a i : ℝ))
    let Q := dense d (fun i => (b i : ℝ))
    (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q = 2 * π * x ∧
      (GAS (field P Q) ↔ yes)

/-- Positive rescaling reproduces either the common denominator
normalization or the factor 12 in the first example. -/
theorem quintic_field {α : ℝ} (h : quinticLabel.represents α) (b c : ℚ) (hc : 0 < c) :
    ThresholdField (c * (α+b)) ((quinticSum b).accepts) := by
  let s : AlgSum := ⟨1,c*b,fun _ => c,fun _ => quinticLabel⟩
  have hs : s.hasValue (c * (α+b)) := by
    refine ⟨fun _ => α,fun _ => h,?_⟩
    simp [s]
    ring
  have hb : s.degreeBound + 1 = 17 := by
    simp [s,AlgSum.degreeBound,quintic_degree]
  obtain ⟨d,hd,hle,a,b',hr,hi,hg,_⟩ := algsum_to_bounded_field hs
  refine ⟨d,hd,hle.trans_eq hb,a,b',hr,hi,hg.trans ?_⟩
  rw [AlgSum.accepts_iff hs,AlgSum.accepts_iff (quintic_value h _)]
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  exact ⟨fun ht => neg_of_mul_neg_right ht hc'.le, mul_neg_of_pos_of_neg hc'⟩

/-- The first turn is 24π(α+7/6). The second is positive. -/
theorem quintic_fields :
    ∃ α : ℝ, quinticLabel.represents α ∧
      ThresholdField (12 * (α + 7/6)) True ∧ ThresholdField (α + 6/5) False := by
  obtain ⟨α,h,_,_⟩ := quintic_label
  refine ⟨α,h,?_,?_⟩
  · simpa [quintic_comparisons.1] using quintic_field h (7/6) 12 (by norm_num)
  · simpa [quintic_comparisons.2] using quintic_field h (6/5) 1 (by norm_num)

end
end PlanarHgas
