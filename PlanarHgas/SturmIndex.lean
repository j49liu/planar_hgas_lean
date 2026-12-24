import PlanarHgas.SturmJumps

/-! Reciprocity for the doubled Cauchy index. A common factor may have
real roots. The recursion carries it unchanged, so no gcd needs to be
computed in the implementation. -/

namespace PlanarHgas.Sturm
open Polynomial

noncomputable section

def index (p q : ℝ[X]) : ℤ :=
  ∑ x ∈ p.roots.toFinset, jump p x * sgn (q.eval x)

variable {p q g : ℝ[X]}

theorem no_common (h : IsCoprime p q) {x : ℝ} (hp : p.eval x = 0) : q.eval x ≠ 0 := by
  intro hq
  obtain ⟨a,b,he⟩ := h
  have hv := congrArg (Polynomial.eval x) he
  simp [hp,hq] at hv

theorem index_sub_mul (p q r : ℝ[X]) : index p (q - p*r) = index p q := by
  refine Finset.sum_congr rfl fun x hx => ?_
  have h : p.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
  rw [eval_sub,eval_mul,h,zero_mul,sub_zero]

theorem index_add (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q) :
    index p q + index q p = topSign (p*q) - botSign (p*q) := by
  have hd : Disjoint p.roots.toFinset q.roots.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact no_common hc (x := x) (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx))
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy))
  rw [← sum_jumps (mul_ne_zero hp hq), roots_mul (mul_ne_zero hp hq),
    Multiset.toFinset_add, Finset.sum_union hd]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro x hx
    exact (jump_mul _ (no_common hc
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)))).symm
  · apply Finset.sum_congr rfl
    intro x hx
    rw [mul_comm p q]
    exact (jump_mul _ (no_common hc.symm
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)))).symm

def boundary (p q : ℝ[X]) : ℤ :=
  topSign p * topSign q - botSign p * botSign q

private theorem top_mul (p q : ℝ[X]) : topSign (p*q) = topSign p * topSign q := by
  rw [topSign,leadingCoeff_mul,sgn_mul]
  rfl

private theorem bot_mul (hp : p ≠ 0) (hq : q ≠ 0) :
    botSign (p*q) = botSign p * botSign q := by
  unfold botSign
  rw [leadingCoeff_mul,natDegree_mul hp hq,pow_add,mul_mul_mul_comm p.leadingCoeff,sgn_mul]

private theorem cancel_sign {x : ℝ} (hx : x ≠ 0) (a b : ℤ) :
    sgn x * a * (sgn x * b) = a * b := by
  rw [mul_mul_mul_comm, ← sgn_mul, sgn_pos (mul_self_pos.mpr hx), one_mul]

theorem boundary_cancel (hg : g ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    boundary (g*p) (g*q) = boundary p q := by
  have hl := leadingCoeff_ne_zero.mpr hg
  unfold boundary
  rw [top_mul,top_mul,bot_mul hg hp,bot_mul hg hq]
  unfold topSign botSign
  rw [cancel_sign hl,cancel_sign (mul_ne_zero hl (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)))]

def loop : ℕ → ℝ[X] → ℝ[X] → ℤ
  | 0, _, _ => 0
  | k+1, a, b => if b = 0 then 0 else boundary a b - loop k b (a % b)

theorem loop_correct {k : ℕ} (hg : g ≠ 0) (hp : p ≠ 0) (hc : IsCoprime p q)
    (hf : g*q ≠ 0 → (g*q).natDegree < k) :
    loop k (g*p) (g*q) = index p q := by
  induction k generalizing p q with
  | zero =>
    have hq : q = 0 := by
      by_contra h
      exact Nat.not_lt_zero _ (hf (mul_ne_zero hg h))
    simp [loop,hq,index]
  | succ k ih =>
    by_cases hq : q = 0
    · simp [loop,hq,index]
    let r := (g*p)/(g*q)
    have he : (g*p) % (g*q) = g*(p - q*r) := by
      rw [EuclideanDomain.mod_eq_sub_mul_div,mul_sub,mul_assoc]
    have hc' : IsCoprime q (p - q*r) := by
      apply IsCoprime.of_add_mul_right_right (z := r)
      rw [mul_comm r q,sub_add_cancel]
      exact hc.symm
    have hf' : g*(p-q*r) ≠ 0 → (g*(p-q*r)).natDegree < k := by
      rw [← he]
      intro h
      have hlt := degree_mod_lt (g*p) (mul_ne_zero hg hq)
      rw [degree_eq_natDegree h,degree_eq_natDegree (mul_ne_zero hg hq)] at hlt
      have hle : ((g*p) % (g*q)).natDegree < (g*q).natDegree := WithBot.coe_lt_coe.mp hlt
      exact hle.trans_le (Nat.le_of_lt_succ (hf (mul_ne_zero hg hq)))
    rw [loop, if_neg (mul_ne_zero hg hq), he, ih hq hc' hf', index_sub_mul,
      boundary_cancel hg hp hq, boundary, ← top_mul, ← bot_mul hp hq, ← index_add hp hq hc,
      add_sub_cancel_right]

end
end PlanarHgas.Sturm
