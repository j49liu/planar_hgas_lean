import PlanarHgas.SturmCount
import PlanarHgas.DenseRat

/-! Executable sign determination over dense rational polynomials. The
specifications quantify over the reals. No call to the algorithm needs a
real root, a factorization or an oracle. -/

namespace PlanarHgas.Sturm
open Polynomial DenseRat

def value (a : List ℚ) (t : ℚ) : ℚ := a.foldr (fun x y => x + t*y) 0

theorem value_eq (a : List ℚ) (t : ℚ) : (value a t : ℝ) = (poly a).eval (t : ℝ) := by
  induction a with
  | nil => simp [value]
  | cons x a ih =>
    change ((x + t * value a t : ℚ) : ℝ) = _
    rw [Rat.cast_add,Rat.cast_mul,ih,poly_cons,eval_add,eval_mul,eval_X,eval_C]

def signQ (t : ℚ) : ℤ := if t < 0 then -1 else if 0 < t then 1 else 0

theorem signQ_eq (t : ℚ) : signQ t = sgn (t : ℝ) := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [sgn_neg (by exact_mod_cast h : (t:ℝ) < 0),signQ,if_pos h]
  · simp [signQ]
  · rw [sgn_pos (by exact_mod_cast h : (0:ℝ) < t),signQ,if_neg h.not_gt,if_pos h]

def ends (a b : List ℚ) : ℤ :=
  signQ (lc a) * signQ (lc b) -
    signQ (lc a * (-1)^deg a) * signQ (lc b * (-1)^deg b)

theorem ends_eq (a b : List ℚ) : ends a b = boundary (poly a) (poly b) := by
  simp only [ends,boundary,topSign,botSign,signQ_eq,deg_eq,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_neg,Rat.cast_one,lc_eq]

def run : ℕ → List ℚ → List ℚ → ℤ
  | 0, _, _ => 0
  | n+1, a, b => if lc b = 0 then 0 else ends a b - run n b (DenseRat.rem a b)

theorem run_eq (n : ℕ) (a b : List ℚ) : run n a b = loop n (poly a) (poly b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [run, loop, lc_eq_zero_iff, ends_eq, ih, poly_rem]

/-- Twice the sum of the signs of w on the distinct roots of a nonzero f. -/
def query (f w : List ℚ) : ℤ :=
  let b := mul (deriv f) w
  run (deg b+1) f b

theorem query_eq (f w : List ℚ) : query f w = twice (poly f) (poly w) := by
  simp only [query,twice,run_eq,deg_eq,poly_mul,poly_deriv]

theorem query_spec {f : List ℚ} (hf : lc f ≠ 0) (w : List ℚ) :
    query f w = 2 * ∑ x ∈ (poly f).roots.toFinset, sgn ((poly w).eval x) := by
  rw [query_eq,twice,tarski ((lc_ne_zero_iff f).mp hf)]

theorem poly_one : poly [1] = 1 := by simp [poly_cons]

def rootFree (f : List ℚ) : Bool := decide (lc f ≠ 0 ∧ query f [1] = 0)

theorem rootFree_spec (f : List ℚ) :
    rootFree f = true ↔ ∀ x : ℝ, (poly f).eval x ≠ 0 := by
  rw [rootFree,decide_eq_true_eq,lc_ne_zero_iff,query_eq,poly_one]
  by_cases hf : poly f = 0
  · simp [hf]
  · rw [and_iff_right hf, no_roots_criterion hf]

/-- Four times the number of roots with strictly positive weight. -/
def positive (f w : List ℚ) : ℤ := query f w + query f (mul w w)

theorem positive_spec {f : List ℚ} (hf : poly f ≠ 0) (w : List ℚ) :
    positive f w = 4 * (((poly f).roots.toFinset.filter
      (fun x => 0 < (poly w).eval x)).card : ℤ) := by
  rw [positive,query_eq,query_eq,poly_mul,positive_count hf]

def negativeAtRoots (f w : List ℚ) : Bool :=
  if lc f = 0 then decide (value w 0 < 0) && rootFree w
  else decide (positive f (neg w) = 2 * query f [1])

theorem negativeAtRoots_spec (f w : List ℚ) :
    negativeAtRoots f w = true ↔ ∀ x : ℝ, (poly f).eval x = 0 → (poly w).eval x < 0 := by
  simp only [negativeAtRoots,lc_eq_zero_iff]
  split
  · rename_i hz
    have h : value w 0 < 0 ↔ (poly w).eval 0 < 0 := by
      simpa using (show (value w 0 : ℝ) < 0 ↔ (poly w).eval (↑(0:ℚ)) < 0 by rw [value_eq])
    simp only [hz, eval_zero, true_implies,Bool.and_eq_true,decide_eq_true_eq,h,rootFree_spec]
    exact negative_everywhere _
  · rename_i hn
    simp only [decide_eq_true_eq,positive,query_eq,poly_mul,poly_neg,poly_one]
    exact negative_criterion hn _

end PlanarHgas.Sturm
