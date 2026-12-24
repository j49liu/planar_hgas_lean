import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Ring

/-! One-sided polynomial signs for the Sturm–Tarski query.
The jump is the right sign minus the left sign. We keep this factor of two
throughout so that the algorithm uses integer arithmetic. -/

namespace PlanarHgas.Sturm
open Filter Topology Polynomial

noncomputable section

def sgn (t : ℝ) : ℤ := (SignType.sign t : ℤ)

@[simp] theorem sgn_zero : sgn 0 = 0 := by simp [sgn]

theorem sgn_pos {t : ℝ} (ht : 0 < t) : sgn t = 1 := by simp [sgn,sign_pos ht]

theorem sgn_neg {t : ℝ} (ht : t < 0) : sgn t = -1 := by simp [sgn,sign_neg ht]

theorem sgn_mul (x y : ℝ) : sgn (x*y) = sgn x * sgn y := by simp [sgn,sign_mul]

theorem sgn_pow (x : ℝ) (k : ℕ) : sgn (x^k) = sgn x ^ k := by simp [sgn,sign_pow]

variable {p q : ℝ[X]} {x : ℝ}

theorem near_nonroot (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, sgn (p.eval y) = sgn (p.eval x) := by
  rcases h.lt_or_gt with h|h
  · exact ((p.continuous.continuousAt).eventually (eventually_lt_nhds h)).mono
      fun _ hy => (sgn_neg hy).trans (sgn_neg h).symm
  · exact ((p.continuous.continuousAt).eventually (eventually_gt_nhds h)).mono
      fun _ hy => (sgn_pos hy).trans (sgn_pos h).symm

private theorem side_signs (p : ℝ[X]) (x : ℝ) :
    ∃ a b : ℤ, (∀ᶠ y in 𝓝[>] x, sgn (p.eval y) = a) ∧
      (∀ᶠ y in 𝓝[<] x, sgn (p.eval y) = b) := by
  by_cases hp : p = 0
  · exact ⟨0,0,by simp [hp],by simp [hp]⟩
  obtain ⟨r,hr,hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have ht := near_nonroot (p := r) (x := x) (mt dvd_iff_isRoot.mpr hn)
  refine ⟨sgn (r.eval x), (-1)^(p.rootMultiplicity x) * sgn (r.eval x), ?_, ?_⟩
  · filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    rw [hr, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sgn_mul, sgn_pow,
      sgn_pos (sub_pos.mpr hy'), one_pow, one_mul, hy]
  · filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    conv_lhs => rw [hr]
    rw [ eval_mul, eval_pow, eval_sub, eval_X, eval_C, sgn_mul, sgn_pow,
      sgn_neg (sub_neg.mpr hy'), hy]

def rightSign (p : ℝ[X]) (x : ℝ) : ℤ := (side_signs p x).choose
def leftSign (p : ℝ[X]) (x : ℝ) : ℤ := (side_signs p x).choose_spec.choose
def jump (p : ℝ[X]) (x : ℝ) : ℤ := rightSign p x - leftSign p x

theorem near_right (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[>] x, sgn (p.eval y) = rightSign p x :=
  (side_signs p x).choose_spec.choose_spec.1

theorem near_left (p : ℝ[X]) (x : ℝ) :
    ∀ᶠ y in 𝓝[<] x, sgn (p.eval y) = leftSign p x :=
  (side_signs p x).choose_spec.choose_spec.2

theorem jump_mul (p : ℝ[X]) (hq : q.eval x ≠ 0) :
    jump (p*q) x = jump p x * sgn (q.eval x) := by
  have ht := near_nonroot hq
  obtain ⟨u,hu,hu',hu''⟩ := ((near_right (p*q) x).and ((near_right p x).and
    (ht.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨v,hv,hv',hv''⟩ := ((near_left (p*q) x).and ((near_left p x).and
    (ht.filter_mono nhdsWithin_le_nhds))).exists
  rw [eval_mul, sgn_mul, hu', hu''] at hu
  rw [eval_mul, sgn_mul, hv', hv''] at hv
  rw [jump, jump, ← hu, ← hv, sub_mul]

theorem jump_zero (h : p.eval x ≠ 0) : jump p x = 0 := by
  have ht := near_nonroot h
  obtain ⟨_,hu,hu'⟩ := ((near_right p x).and (ht.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨_,hv,hv'⟩ := ((near_left p x).and (ht.filter_mono nhdsWithin_le_nhds)).exists
  rw [jump, ← hu, ← hv, hu', hv', sub_self]

theorem jump_linear (x : ℝ) : jump (X - C x) x = 2 := by
  obtain ⟨u,hu,hu'⟩ := ((near_right (X - C x) x).and self_mem_nhdsWithin).exists
  obtain ⟨v,hv,hv'⟩ := ((near_left (X - C x) x).and self_mem_nhdsWithin).exists
  rw [jump, ← hu, ← hv, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C,
    sgn_pos (sub_pos.mpr hu'), sgn_neg (sub_neg.mpr hv')]
  norm_num

theorem jump_simple (h : p.eval x = 0) (hd : p.derivative.eval x ≠ 0) :
    jump p x = 2 * sgn (p.derivative.eval x) := by
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from h)
  have he : p.derivative.eval x = r.eval x := by
    rw [hr,derivative_mul,derivative_X_sub_C]
    simp
  rw [he] at hd ⊢
  rw [hr,jump_mul _ hd,jump_linear]

end
end PlanarHgas.Sturm
