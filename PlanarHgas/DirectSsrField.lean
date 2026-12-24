import PlanarHgas.DirectSsr

/-! Exact output on both branches of the signed square-root construction. -/

namespace PlanarHgas.DirectSsr
open BitWords DenseRat Polynomial IntegralField GasInput
open private slot form spin_spec from PlanarHgas.IntegralFieldReduction

def data (b : ℤ) (ts : List SsrTerm) : FieldData :=
  let p := integerForms b ts
  let n := 2 * ts.length
  ⟨n+1, spin (n := n) (fun i => slot p.1 i.val) (fun i => slot p.2 i.val)⟩

theorem data_degree (b : ℤ) (ts : List SsrTerm) :
    (data b ts).1 = 2 * ts.length + 1 := rfl

theorem integral_coefficients (b : ℤ) (ts : List SsrTerm) :
    ∀ i, ∃ a c : ℤ, (data b ts).2.1 i = a ∧ (data b ts).2.2 i = c :=
  fun _ => ⟨_,_,rfl,rfl⟩

private theorem form_eq (n : ℕ) (p : List ℤ) :
    form (n := n) (fun i => slot p i.val) =
      homogenize n ((intPoly p).map (algebraMap ℤ ℝ)) := by
  unfold form homogenize
  apply congrArg (dense n)
  funext i
  rw [coeff_map,coeff_intPoly]
  rfl

private theorem components (b : ℤ) (ts : List SsrTerm) :
    let q := pair (integerForms b ts)
    let U := homogenize (2*ts.length) q.num
    let V := homogenize (2*ts.length) q.den
    let g := data b ts
    dense g.1 (realCoeffs g.2.1) = spinX U V ∧ dense g.1 (realCoeffs g.2.2) = spinY U V := by
  have e := spin_spec (n := 2*ts.length) (fun i => slot (integerForms b ts).1 i.val)
    (fun i => slot (integerForms b ts).2 i.val)
  rw [form_eq, form_eq] at e
  exact e

theorem data_spec {ts : List SsrTerm} (b : ℤ) (h : ∀ t ∈ ts, 0 < t.2) :
    let g := data b ts
    let P := dense g.1 (realCoeffs g.2.1)
    let Q := dense g.1 (realCoeffs g.2.2)
    (∀ θ, 0 < angular P Q θ) ∧ turnIntegral P Q = 2 * Real.pi * ssrValue b ts ∧
    (fieldGas g ↔ ssrValue b ts < 0) := by
  let q := pair (integerForms b ts)
  let U := homogenize (2*ts.length) q.num
  let V := homogenize (2*ts.length) q.den
  let D := q.den.eval
  let A (x : ℝ) := -(q.num.eval x / (1+x^2))
  obtain ⟨ha,hd,hpos,he⟩ := integer_forms b h
  have hu (x : ℝ) : U 1 x = -(if 0 < D 0 then 1 else -1) * (1+x^2) * A x := by
    rw [if_pos (show 0 < D 0 from hpos _)]
    unfold U A
    rw [homogenize_eval ha]
    field_simp
    rfl
  have hv (x : ℝ) : V 1 x = D x := homogenize_eval hd.le _
  have h₀ : V 0 1 ≠ 0 := by
    unfold V
    rw [← hd]
    exact homogenize_top (fun e => (hpos 0).ne' (by simp [e]))
  have hV : ContDiff ℝ 1 (fun z : Plane => V z.1 z.2) := dense_smooth _ _
  obtain ⟨hne,_,ht,hg⟩ := spin_integral_sign (even_two_mul ts.length)
    (U := U) (V := V) (A := A) (D := D) (dense_homogeneous _ _) (dense_homogeneous _ _)
    (dense_smooth _ _) hV hu hv h₀ (fun t => (hpos t).ne')
  have hj : (∫ t : ℝ, A t / D t) = -Real.pi * ssrValue b ts := by
    rw [← value b h]
    congr 1
    funext t
    rw [← he, ← neg_div]
  dsimp only [fieldGas]
  rw [(components b ts).1, (components b ts).2]
  refine ⟨?_,ht.trans (by rw [hj]; ring),hg.trans ?_⟩
  · intro θ
    have hc : Continuous (angular (spinX U V) (spinY U V)) := by
      rw [funext (spin_angular U V)]
      exact hV.continuous.comp (Real.continuous_cos.prodMk Real.continuous_sin)
    have hz : 0 < angular (spinX U V) (spinY U V) 0 := by
      rw [spin_angular, Real.cos_zero, Real.sin_zero, hv]
      exact hpos _
    by_contra! hθ
    obtain ⟨u,hu⟩ := intermediate_value_univ θ 0 hc ⟨hθ,hz.le⟩
    exact hne u hu
  · rw [hj,neg_mul,neg_pos]
    exact ⟨fun ht => neg_of_mul_neg_right ht Real.pi_pos.le, mul_neg_of_pos_of_neg Real.pi_pos⟩

def integral (b : ℤ) (ts : List SsrTerm) : List ℤ × List ℤ :=
  let p := forms b ts
  clearPair (DenseRat.neg p.1) (DenseRat.mul [1,0,1] p.2)

theorem integral_spec {ts : List SsrTerm} (b : ℤ) (h : ∀ t ∈ ts, 0 < t.2) :
    let q := pair (integral b ts)
    q.valid ∧ q.D.natDegree = 2 * ts.length + 2 ∧ q.value = -Real.pi * ssrValue b ts ∧
    (q.accepts ↔ ssrValue b ts < 0) := by
  intro q
  obtain ⟨hu,hv,hn⟩ := degrees b ts
  have hc : (poly [1,0,1]).natDegree = 2 := by
    rw [quadratic, natDegree_add_eq_right_of_natDegree_lt (by simp)]
    simp
  have hd : (poly (DenseRat.mul [1,0,1] (forms b ts).2)).natDegree = 2 * ts.length + 2 := by
    rw [poly_mul,natDegree_mul (ne_zero_of_natDegree_gt (n := 0) (by omega)) hn,hc,hv,add_comm]
  have hvd : q.valid := by
    apply clearPair_valid
    · right
      rw [poly_neg,natDegree_neg,hd]
      omega
    · intro t
      rw [poly_mul,quadratic,eval_mul,eval_add,eval_one,eval_pow,eval_X]
      exact mul_ne_zero (by positivity) (positive b h _).ne'
  have hj : q.value = -Real.pi * ssrValue b ts := by
    unfold q integral
    rw [clearPair_value,← value b h]
    congr 1
    funext t
    rw [poly_mul,quadratic,eval_mul,eval_add,eval_one,eval_pow,eval_X,poly_neg,eval_neg,
      neg_div,← div_div,quotient b h]
  refine ⟨hvd,?_,hj,?_⟩
  · rw [← natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)]
    change q.den.natDegree = _
    obtain ⟨d,hpos,_,hd'⟩ := clearPair_eq (DenseRat.neg (forms b ts).1)
      (DenseRat.mul [1,0,1] (forms b ts).2)
    change q.den = _ at hd'
    rw [hd',natDegree_C_mul hpos.ne',hd]
  · rw [IntegralInput.accepts,and_iff_right hvd,hj,neg_mul,neg_pos]
    exact ⟨fun ht => neg_of_mul_neg_right ht Real.pi_pos.le, mul_neg_of_pos_of_neg Real.pi_pos⟩

end PlanarHgas.DirectSsr
