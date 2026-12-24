import PlanarHgas.TraceTest
import PlanarHgas.DenseAlgSum

/-! A rational zero test with a specified pairwise trace evaluator.
Only products of the form x y^k occur. Each row count is bounded by
the degree of the input defining polynomial for y. -/
namespace PlanarHgas.DenseRat
open Polynomial TraceTest

def unitTerm (b : ℚ) : Summand := (b,[-1,1],0,2)

theorem unitTerm_spec (b : ℚ) : (labelOf (unitTerm b)).represents 1 := by
  norm_num [RootLabel.represents,labelOf,unitTerm,intPoly]
  intros
  linarith

theorem label_degree {t : Summand} {x : ℝ} (hx : (labelOf t).represents x) :
    (minpoly ℚ x).natDegree ≤ deg (asRat t.2.1) := by
  let p := (labelOf t).poly.map (algebraMap ℤ ℚ)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff
    (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr (fun e => hx.2.1 (by simp [e]))
  have he : aeval x p = 0 := by
    rw [← eval_map_algebraMap]
    unfold p
    rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq]
    exact hx.2.2.2.1
  have hd := natDegree_le_of_dvd (minpoly.dvd ℚ x he) hp
  unfold p at hd
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hd
  rw [deg_asRat]
  exact hd

abbrev PairEval := Summand → Summand → ℕ → ℚ

def Evaluates (f : PairEval) : Prop :=
  ∀ (s t : Summand) (k : ℕ) (x y : ℝ), (labelOf s).represents x →
    (labelOf t).represents y → f s t k = mean (minpoly ℚ (x * y^k))

def traceRows (f : PairEval) (ts : List Summand) : Bool :=
  ts.all fun t => (List.range (deg (asRat t.2.1))).all fun k =>
    decide ((ts.map (fun s => s.1 * f s t k)).sum = 0)

def zeroTest (f : PairEval) (b : ℚ) (ts : List Summand) : Bool :=
  checks ts && traceRows f (unitTerm b :: ts)

private theorem sum_terms (ts : List Summand) (g : Summand → ℚ) :
    (ts.map g).sum = ∑ j : Fin ts.length, g (ts.get j) := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    erw [List.map_cons,List.sum_cons,ih,Fin.sum_univ_succ (fun i : Fin (xs.length+1) => g ((x::xs).get i))]
    rfl

theorem traceRows_spec {f : PairEval} (hf : Evaluates f) (ts : List Summand)
    (x : Fin ts.length → ℝ) (hx : ∀ i, (labelOf (ts.get i)).represents (x i)) :
    traceRows f ts = true ↔ ∑ i, ((ts.get i).1 : ℝ) * x i = 0 := by
  rw [algebraic_criterion x (fun i => (ts.get i).1)
    (fun i => deg (asRat (ts.get i).2.1)) (fun i => RootLabel.algebraic (hx i))
    (fun i => label_degree (hx i))]
  simp only [traceRows,List.all_eq_true,List.mem_range,decide_eq_true_eq,sum_terms]
  have he (j i k) := hf _ _ k _ _ (hx j) (hx i)
  constructor
  · intro h i k hk
    simpa only [he] using h (ts.get i) (ts.get_mem i) k hk
  · intro h t ht k hk
    obtain ⟨i,rfl⟩ := List.get_of_mem ht
    simpa only [he] using h i k hk

theorem zeroTest_spec {f : PairEval} (hf : Evaluates f) (b : ℚ) (ts : List Summand) :
    zeroTest f b ts = true ↔ (algInput b ts).hasValue 0 := by
  rw [zeroTest,Bool.and_eq_true,checks_iff b]
  by_cases h : ∃ x, (algInput b ts).hasValue x
  · rw [and_iff_right h]
    obtain ⟨x,hx⟩ := h
    obtain ⟨g,hg,he⟩ := hx
    let y : Fin (ts.length + 1) → ℝ := Fin.cons 1 g
    have hy (i : Fin (ts.length + 1)) :
        (labelOf ((unitTerm b :: ts).get i)).represents (y i) :=
      Fin.cases (unitTerm_spec b) (fun i => hg i) i
    rw [traceRows_spec hf (unitTerm b :: ts) y hy]
    have he' : (∑ i : Fin (ts.length + 1), (((unitTerm b :: ts).get i).1 : ℝ)*y i) = x := by
      rw [Fin.sum_univ_succ]
      change (b : ℝ) * 1 + ∑ i : Fin ts.length, ((ts.get i).1 : ℝ) * g i = x
      rw [mul_one]
      exact he.symm
    erw [he']
    exact ⟨fun h0 => h0 ▸ (show (algInput b ts).hasValue x from ⟨g,hg,he⟩),
      fun h0 => AlgSum.unique ⟨g,hg,he⟩ h0⟩
  · exact iff_of_false (fun ht => h ht.1) (fun ht => h ⟨_,ht⟩)

end PlanarHgas.DenseRat
