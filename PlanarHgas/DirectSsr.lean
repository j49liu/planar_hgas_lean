import PlanarHgas.BitSsr
import PlanarHgas.SquareRootSum

/-! A dense integer realization of the direct square-root construction.
The offset has constant denominator, so the degree only grows by two
per term. The change of variables contributes the final quadratic
factor in the integral, but not in the field. -/

namespace PlanarHgas.DirectSsr

open BitWords DenseRat Polynomial

def term (t : SsrTerm) : Fraction :=
  let k := ((t.1*t.2 : ℤ) : ℚ)
  ([k,0,k],[t.2,0,1])

def forms (b : ℤ) (ts : List SsrTerm) : Fraction :=
  (ts.map term).foldr combine ([b],[1])

private theorem quadratic (a : ℤ) :
    poly [(a : ℚ),0,1] = C (a : ℝ) + X^2 := by
  simp [poly_cons, sq]

private theorem numerator (t : SsrTerm) :
    poly (term t).1 = C ((t.1 : ℝ) * t.2) * (1+X^2) := by
  simp [term,poly_cons]
  ring

private theorem quadratic_degree (a : ℤ) :
    (poly [(a : ℚ),0,1]).natDegree = 2 := by
  rw [quadratic, natDegree_add_eq_right_of_natDegree_lt (by simp)]
  simp

theorem degrees (b : ℤ) (ts : List SsrTerm) :
    (poly (forms b ts).1).natDegree ≤ 2 * ts.length ∧
    (poly (forms b ts).2).natDegree = 2 * ts.length ∧ poly (forms b ts).2 ≠ 0 := by
  induction ts with
  | nil => simp [forms,poly_cons]
  | cons t ts ih =>
    have hd : (poly (term t).2).natDegree = 2 := quadratic_degree _
    have hn : poly (term t).2 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    have ha : (poly (term t).1).natDegree ≤ 2 := by
      rw [numerator]
      exact (natDegree_C_mul_le _ _).trans (by compute_degree!)
    rw [show forms b (t::ts) = combine (term t) (forms b ts) by rfl, List.length_cons]
    simp only [combine, poly_add, poly_mul]
    rw [natDegree_mul hn ih.2.2]
    refine ⟨?_,by omega,mul_ne_zero hn ih.2.2⟩
    apply natDegree_add_le_of_degree_le <;> exact natDegree_mul_le.trans (by omega)

theorem positive {ts : List SsrTerm} (b : ℤ) (h : ∀ t ∈ ts, 0 < t.2) (x : ℝ) :
    0 < (poly (forms b ts).2).eval x := by
  induction ts with
  | nil => simp [forms,poly_cons]
  | cons t ts ih =>
    have ht : 0 < (t.2:ℝ) := by exact_mod_cast h t List.mem_cons_self
    change 0 < (poly (DenseRat.mul [(t.2:ℚ),0,1] (forms b ts).2)).eval x
    rw [poly_mul, quadratic, eval_mul, eval_add, eval_C, eval_pow, eval_X]
    exact mul_pos (by positivity) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

noncomputable def expression (b : ℤ) (ts : List SsrTerm) (x : ℝ) :=
  (b : ℝ) / (1 + x^2) +
    ∑ i : Fin ts.length, ((ts.get i).1 : ℝ) * (ts.get i).2 / ((ts.get i).2 + x^2)

private theorem expression_cons (b : ℤ) (t : SsrTerm) (ts : List SsrTerm) (x : ℝ) :
    expression b (t :: ts) x = (t.1 : ℝ) * t.2 / (t.2 + x^2) + expression b ts x := by
  unfold expression
  let f := fun u : SsrTerm => (u.1:ℝ)*u.2/(u.2+x^2)
  change (b:ℝ)/(1+x^2) + (∑ i : Fin (ts.length+1), f ((t::ts).get i)) = _
  unfold f
  rw [Fin.sum_univ_succ (n := ts.length)]
  rw [add_left_comm]
  rfl

theorem quotient {ts : List SsrTerm} (b : ℤ) (h : ∀ t ∈ ts, 0 < t.2) (x : ℝ) :
    (poly (forms b ts).1).eval x / (1+x^2) / (poly (forms b ts).2).eval x =
      expression b ts x := by
  induction ts with
  | nil => simp [forms,poly_cons,expression]
  | cons t ts ih =>
    have ht : 0 < (t.2:ℝ) := by exact_mod_cast h t List.mem_cons_self
    have ht' : 0 < (t.2:ℝ) + x^2 := by positivity
    have hl : ∀ u ∈ ts, 0 < u.2 := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hn := positive b hl x
    have hd : poly (term t).2 = C (t.2:ℝ) + X^2 := quadratic _
    rw [show forms b (t::ts) = combine (term t) (forms b ts) by rfl,expression_cons,← ih hl]
    simp only [combine,poly_add,poly_mul,numerator,hd,eval_mul,eval_add,eval_pow,eval_X,eval_C,
      eval_one]
    field_simp

theorem value {ts : List SsrTerm} (b : ℤ) (h : ∀ t ∈ ts, 0 < t.2) :
    (∫ x : ℝ, -expression b ts x) = -Real.pi * ssrValue b ts := by
  exact integral_squareRootSum Finset.univ b (fun i : Fin ts.length => (ts.get i).1)
    (fun i => (ts.get i).2) (fun i _ => Int.cast_pos.mpr (h _ (ts.get_mem i)))

def integerForms (b : ℤ) (ts : List SsrTerm) :=
  clearPair (forms b ts).1 (forms b ts).2

/-- Integer coefficients after clearing the common denominator. -/
theorem integer_forms {ts : List SsrTerm} (b : ℤ) (h : ∀ t ∈ ts, 0 < t.2) :
    let q := pair (integerForms b ts)
    q.num.natDegree ≤ 2 * ts.length ∧ q.den.natDegree = 2 * ts.length ∧
    (∀ x, 0 < q.den.eval x) ∧
    (∀ x, q.num.eval x / (1+x^2) / q.den.eval x = expression b ts x) := by
  intro q
  obtain ⟨d,hd,h₁,h₂⟩ := clearPair_eq (forms b ts).1 (forms b ts).2
  change q.num = _ at h₁
  change q.den = _ at h₂
  rw [h₁,h₂,natDegree_C_mul hd.ne',natDegree_C_mul hd.ne']
  refine ⟨(degrees b ts).1,(degrees b ts).2.1,?_,?_⟩
  · intro x
    rw [eval_mul,eval_C]
    exact mul_pos hd (positive b h x)
  · intro x
    rw [eval_mul,eval_mul,eval_C,mul_div_assoc, mul_div_mul_left _ _ hd.ne',quotient b h]

end PlanarHgas.DirectSsr
