import PlanarHgas.RayJets
import PlanarHgas.SturmAlgorithm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! An executable local domination test on the affine line. A sum of
squares encodes simultaneous derivative vanishing in a single Sturm query.
If that sum is identically zero we test the whole line by checking both
ends and the critical points. -/

namespace PlanarHgas.RayTest
open Polynomial Set Filter Topology DenseRat Sturm

private theorem sign_nonpos (x : ℝ) : sgn x ≤ 0 ↔ x ≤ 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sgn_neg h]
    exact iff_of_true (by decide) h.le
  · simp
  · rw [sgn_pos h]
    exact iff_of_false (by decide) h.not_ge

private theorem global_nonpos (p : ℝ[X]) :
    (∀ x : ℝ, p.eval x ≤ 0) ↔
      topSign p ≤ 0 ∧ botSign p ≤ 0 ∧
      (p.derivative ≠ 0 → ∀ x : ℝ, p.derivative.eval x = 0 → p.eval x ≤ 0) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (top_eventually p).exists
    obtain ⟨y,hy⟩ := (bot_eventually p).exists
    rw [← hx, ← hy, sign_nonpos, sign_nonpos]
    exact ⟨h x,h y,fun _ t _ => h t⟩
  rintro ⟨ht,hb,hc⟩ t
  obtain ⟨l,hle,hl⟩ := ((eventually_lt_atBot t).and (bot_eventually p)).exists
  obtain ⟨r,hre,hr⟩ := ((eventually_gt_atTop t).and (top_eventually p)).exists
  rw [← hl, sign_nonpos] at hb
  rw [← hr, sign_nonpos] at ht
  by_cases hd : p.derivative = 0
  · rw [eq_C_of_derivative_eq_zero hd] at hb ⊢
    simpa using hb
  have hm : t ∈ Icc l r := ⟨hle.le,hre.le⟩
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,hm⟩ p.continuous.continuousOn
  apply (hmax hm).trans
  rcases hx.1.eq_or_lt with h | h
  · exact h ▸ hb
  rcases hx.2.eq_or_lt with h' | h'
  · exact h'.symm ▸ ht
  exact hc hd x ((hmax.isLocalMax (Icc_mem_nhds h h')).hasDerivAt_eq_zero (p.hasDerivAt x))

private theorem positive_zero {f : List ℚ} (hf : poly f ≠ 0) (p : List ℚ) :
    positive f p = 0 ↔ ∀ x : ℝ, (poly f).eval x = 0 → (poly p).eval x ≤ 0 := by
  rw [positive_spec hf]
  simp only [mul_eq_zero, Int.natCast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Multiset.mem_toFinset, mem_roots hf, IsRoot, not_lt]
  norm_num

def nonpositive (p : List ℚ) : Bool :=
  decide (signQ (lc p) ≤ 0 ∧ signQ (lc p * (-1)^deg p) ≤ 0 ∧
    (lc (DenseRat.deriv p) ≠ 0 → positive (DenseRat.deriv p) p = 0))

theorem nonpositive_spec (p : List ℚ) :
    nonpositive p = true ↔ ∀ x : ℝ, (poly p).eval x ≤ 0 := by
  rw [nonpositive, decide_eq_true_eq, global_nonpos, signQ_eq, signQ_eq]
  simp only [topSign, botSign, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    lc_eq, deg_eq, lc_ne_zero_iff, poly_deriv]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro h
  have hn : poly (DenseRat.deriv p) ≠ 0 := by rwa [poly_deriv]
  simpa only [poly_deriv] using positive_zero hn p

def nonpositiveAtZeros (f p : List ℚ) : Bool :=
  if lc f = 0 then nonpositive p else decide (positive f p = 0)

theorem nonpositiveAtZeros_spec (f p : List ℚ) :
    nonpositiveAtZeros f p = true ↔ ∀ x : ℝ, (poly f).eval x = 0 → (poly p).eval x ≤ 0 := by
  rw [nonpositiveAtZeros]
  split
  · rename_i h
    simp [(lc_eq_zero_iff f).mp h, nonpositive_spec]
  · rename_i h
    rw [decide_eq_true_eq, positive_zero ((lc_ne_zero_iff f).mp h)]

def diff (p : List ℚ) (n : ℕ) : List ℚ := DenseRat.deriv^[n] p

theorem eval_diff (p : List ℚ) (x : ℝ) (n : ℕ) :
    (poly (diff p n)).eval x = jet (poly p) x n := by
  have h : poly (diff p n) = derivative^[n] (poly p) := by
    unfold diff
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', poly_deriv, ih]
  rw [h,jet]

def squares (p : List ℚ) : ℕ → List ℚ
  | 0 => []
  | n+1 =>
    let u := diff p n
    DenseRat.add (squares p n) (DenseRat.mul u u)

private theorem squares_nonneg (p : List ℚ) (x : ℝ) (n : ℕ) :
    0 ≤ (poly (squares p n)).eval x := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    simp only [squares,poly_add,poly_mul,eval_add,eval_mul]
    exact add_nonneg ih (mul_self_nonneg _)

private theorem squares_zero (p : List ℚ) (x : ℝ) (n : ℕ) :
    (poly (squares p n)).eval x = 0 ↔ ∀ j < n, jet (poly p) x j = 0 := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    simp only [squares,poly_add,poly_mul,eval_add,eval_mul]
    rw [add_eq_zero_iff_of_nonneg (squares_nonneg _ _ _) (mul_self_nonneg _),
      mul_self_eq_zero, eval_diff, ih]
    exact ⟨fun h j hj => (Nat.le_of_lt_succ hj).eq_or_lt.elim
      (fun he => he.symm ▸ h.2) (h.1 j), fun h =>
        ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self _)⟩⟩

def atOrder (p q : List ℚ) (n : ℕ) : Bool :=
  let f := DenseRat.add (squares p n) (squares q (n+1))
  let w := diff p n
  nonpositiveAtZeros f w && nonpositiveAtZeros f (scale ((-1)^n) w)

theorem atOrder_spec (p q : List ℚ) (n : ℕ) :
    atOrder p q n = true ↔ ∀ x : ℝ, JetTest (poly p) (poly q) x n := by
  simp only [atOrder, Bool.and_eq_true, nonpositiveAtZeros_spec, poly_add, eval_add,
    poly_scale, eval_mul, eval_C, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, eval_diff,
    add_eq_zero_iff_of_nonneg (squares_nonneg _ _ _) (squares_nonneg _ _ _),
    squares_zero, Nat.lt_succ_iff, JetTest]
  exact ⟨fun h x hp hq => ⟨h.1 x ⟨hp,hq⟩, h.2 x ⟨hp,hq⟩⟩, fun h =>
    ⟨fun x hx => (h x hx.1 hx.2).1, fun x hx => (h x hx.1 hx.2).2⟩⟩

/-- Decide local upper domination at every finite real argument. -/
def dominated (p q : List ℚ) : Bool := (List.range (deg p + 1)).all (atOrder p q)

theorem dominated_spec (p q : List ℚ) :
    dominated p q = true ↔ ∀ x : ℝ, LocalBound (poly p).eval (poly q).eval x := by
  simp only [dominated, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, deg_eq, atOrder_spec,
    local_iff_jets]
  exact ⟨fun h x n hn => h n hn x, fun h n hn x => h x n hn⟩

end PlanarHgas.RayTest
