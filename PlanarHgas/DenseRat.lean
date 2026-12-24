import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Executable arithmetic for dense rational polynomials

The coefficient of `X ^ i` occupies position `i`. Every list is a valid input,
including the empty list and lists with trailing zeros. The operations compute
over the rationals. Their specifications use real polynomials so that the same
coefficients can be used directly in a Sturm sequence over the reals.
-/

namespace PlanarHgas.DenseRat

open Polynomial

/-- Interpret ascending rational coefficients as a real polynomial by Horner's rule. -/
noncomputable def poly : List ℚ → ℝ[X]
  | [] => 0
  | x :: a => C (x : ℝ) + X * poly a

@[simp] theorem poly_nil : poly [] = 0 := rfl

theorem poly_cons (x : ℚ) (a : List ℚ) :
    poly (x :: a) = C (x : ℝ) + X * poly a := rfl

theorem poly_eval (a : List ℚ) (t : ℝ) :
    (poly a).eval t = ∑ i : Fin a.length, ((a.get i : ℚ) : ℝ) * t ^ i.val := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [poly_cons, eval_add, eval_C, eval_mul, eval_X, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (fun i : Fin (a.length + 1) =>
      (((x :: a).get i : ℚ) : ℝ) * t ^ i.val)).symm
    simp only [List.get_cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change t * ((a.get i : ℝ) * t ^ i.val) = (a.get i : ℝ) * (t ^ i.val * t)
    rw [mul_comm t, mul_assoc]

/-- The degree and leading coefficient are found together in one traversal. -/
private def lead : List ℚ → ℕ × ℚ
  | [] => (0, 0)
  | x :: a =>
    let u := lead a
    if u.2 = 0 then (0, x) else (u.1 + 1, u.2)

/-- The degree of the zero polynomial is taken to be zero, as in `natDegree`. -/
def deg (a : List ℚ) : ℕ := (lead a).1

/-- The last nonzero coefficient, or zero when all coefficients vanish. -/
def lc (a : List ℚ) : ℚ := (lead a).2

private theorem lead_spec (a : List ℚ) :
    (lead a).1 = (poly a).natDegree ∧ ((lead a).2 : ℝ) = (poly a).leadingCoeff := by
  induction a with
  | nil => simp [lead]
  | cons x a ih =>
    have h : (lead a).2 = 0 ↔ poly a = 0 := by
      rw [← Rat.cast_eq_zero (α := ℝ), ih.2, leadingCoeff_eq_zero]
    by_cases hz : poly a = 0
    · simp [lead, h.mpr hz, poly_cons, hz]
    · have hlt : (C (x : ℝ)).natDegree < (X * poly a).natDegree := by
        rw [natDegree_C, natDegree_X_mul hz]
        exact Nat.zero_lt_succ _
      simp only [lead, if_neg (h.not.mpr hz), poly_cons, natDegree_add_eq_right_of_natDegree_lt hlt,
        leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), natDegree_X_mul hz, leadingCoeff_mul,
        leadingCoeff_X, one_mul, ih.1, ih.2, and_self]

theorem deg_eq (a : List ℚ) : deg a = (poly a).natDegree := (lead_spec a).1

theorem lc_eq (a : List ℚ) : (lc a : ℝ) = (poly a).leadingCoeff := (lead_spec a).2

theorem lc_eq_zero_iff (a : List ℚ) : lc a = 0 ↔ poly a = 0 := by
  rw [← Rat.cast_eq_zero (α := ℝ), lc_eq, leadingCoeff_eq_zero]

theorem lc_ne_zero_iff (a : List ℚ) : lc a ≠ 0 ↔ poly a ≠ 0 := (lc_eq_zero_iff a).not

/-- Add lists of coefficients, treating missing coefficients as zeros. -/
def add : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: add a b

theorem poly_add (a b : List ℚ) : poly (add a b) = poly a + poly b := by
  induction a generalizing b with
  | nil => simp [add]
  | cons x a ih =>
    cases b with
    | nil => simp [add]
    | cons y b =>
      rw [add, poly_cons, poly_cons, poly_cons, ih, Rat.cast_add, map_add]
      ring

/-- Multiply each coefficient by a rational number. -/
def scale (c : ℚ) (a : List ℚ) : List ℚ := a.map (c * ·)

theorem poly_scale (c : ℚ) (a : List ℚ) : poly (scale c a) = C (c : ℝ) * poly a := by
  induction a with
  | nil => simp [scale]
  | cons x a ih =>
    change poly (c * x :: scale c a) = _
    rw [poly_cons, poly_cons, ih, Rat.cast_mul, map_mul]
    ring

/-- Negate every coefficient. -/
def neg (a : List ℚ) : List ℚ := scale (-1) a

theorem poly_neg (a : List ℚ) : poly (neg a) = -poly a := by
  simp [neg, poly_scale]

/-- Subtract the second polynomial from the first. -/
def sub (a b : List ℚ) : List ℚ := add a (neg b)

theorem poly_sub (a b : List ℚ) : poly (sub a b) = poly a - poly b := by
  rw [sub, poly_add, poly_neg, sub_eq_add_neg]

/-- Multiply by shifting each partial product by one place in Horner's rule. -/
def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: a, b => add (scale x b) (0 :: mul a b)

theorem poly_mul (a b : List ℚ) : poly (mul a b) = poly a * poly b := by
  induction a with
  | nil => simp [mul]
  | cons x a ih =>
    rw [mul, poly_add, poly_scale, poly_cons, poly_cons, ih, Rat.cast_zero, map_zero]
    ring

/-- Multiply consecutive coefficients by `i`, `i + 1`, and so on. -/
private def weigh : ℕ → List ℚ → List ℚ
  | _, [] => []
  | i, x :: a => (i * x) :: weigh (i + 1) a

private theorem poly_weigh (i : ℕ) (a : List ℚ) :
    poly (weigh i a) = C (i : ℝ) * poly a + X * derivative (poly a) := by
  induction a generalizing i with
  | nil => simp [weigh]
  | cons x a ih =>
    rw [weigh, poly_cons, poly_cons, ih, map_add, derivative_C, derivative_mul, derivative_X,
      Rat.cast_mul, Rat.cast_natCast, map_mul, Nat.cast_succ, map_add, map_one]
    ring

/-- Formal derivative in ascending coefficient order. -/
def deriv : List ℚ → List ℚ
  | [] => []
  | _ :: a => weigh 1 a

theorem poly_deriv (a : List ℚ) : poly (deriv a) = derivative (poly a) := by
  cases a with
  | nil => simp [deriv]
  | cons x a => simp [deriv, poly_weigh, poly_cons, derivative_mul]

/-- Drop trailing zeros, representing the zero polynomial by the empty list. -/
def trim : List ℚ → List ℚ
  | [] => []
  | x :: a =>
    match trim a with
    | [] => if x = 0 then [] else [x]
    | y :: b => x :: y :: b

theorem poly_trim (a : List ℚ) : poly (trim a) = poly a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [trim, poly_cons, ← ih]
    cases trim a with
    | nil =>
      by_cases hx : x = 0
      · simp [hx]
      · simp only [if_neg hx, poly_cons]
    | cons y b => rfl

/-- Multiplication by a power of the indeterminate. -/
def shift (n : ℕ) (a : List ℚ) : List ℚ := List.replicate n 0 ++ a

theorem poly_shift (n : ℕ) (a : List ℚ) : poly (shift n a) = X ^ n * poly a := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    change poly (0 :: shift n a) = _
    rw [poly_cons, ih, Rat.cast_zero, map_zero, zero_add, pow_succ', mul_assoc]

/-- One step of long division. The caller checks that both leading coefficients
are nonzero and that the degree of the dividend is at least that of the divisor. -/
private def cancel (a b : List ℚ) : List ℚ :=
  sub a (shift (deg a - deg b) (scale (lc a / lc b) b))

private theorem poly_cancel (a b : List ℚ) :
    poly (cancel a b) = poly a -
      C ((poly a).leadingCoeff / (poly b).leadingCoeff) *
        X ^ ((poly a).natDegree - (poly b).natDegree) * poly b := by
  rw [cancel, poly_sub, poly_shift, poly_scale, deg_eq, deg_eq, Rat.cast_div, lc_eq, lc_eq]
  ring

private theorem cancel_degree (a b : List ℚ) (ha : poly a ≠ 0) (hb : poly b ≠ 0)
    (hle : deg b ≤ deg a) : (poly (cancel a b)).degree < (poly a).degree := by
  rw [deg_eq, deg_eq] at hle
  have hq := div_ne_zero (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hb)
  have hm := mul_ne_zero (C_ne_zero.mpr hq)
    (pow_ne_zero ((poly a).natDegree - (poly b).natDegree) (X_ne_zero (R := ℝ)))
  rw [poly_cancel]
  apply degree_sub_lt _ ha
  · rw [leadingCoeff_mul, leadingCoeff_C_mul_X_pow,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hb)]
  · rw [degree_eq_natDegree ha, degree_eq_natDegree (mul_ne_zero hm hb),
      natDegree_mul hm hb, natDegree_C_mul_X_pow _ _ hq, Nat.sub_add_cancel hle]

private theorem cancel_mod (a b : List ℚ) :
    poly a % poly b = poly (cancel a b) % poly b := by
  apply Polynomial.mod_eq_of_dvd_sub
  rw [poly_cancel, sub_sub_cancel]
  exact dvd_mul_left _ _

/-- Each cancellation drops the degree. The initial degree plus one also
covers the step that cancels a nonzero constant. -/
private def remAux (b : List ℚ) : ℕ → List ℚ → List ℚ
  | 0, _ => []
  | n + 1, a =>
    if lc a = 0 then []
    else if lc b = 0 ∨ deg a < deg b then a
    else remAux b n (cancel a b)

private theorem poly_remAux (b : List ℚ) (n : ℕ) (a : List ℚ)
    (h : poly a ≠ 0 → (poly a).natDegree < n) :
    poly (remAux b n a) = poly a % poly b := by
  induction n generalizing a with
  | zero =>
    have ha : poly a = 0 := by
      by_contra hn
      exact Nat.not_lt_zero _ (h hn)
    simp [remAux, ha]
  | succ n ih =>
    rw [remAux]
    split
    · rename_i hz
      simp [(lc_eq_zero_iff a).mp hz]
    · rename_i hne
      have ha := (lc_ne_zero_iff a).mp hne
      split
      · rename_i hstop
        by_cases hz : poly b = 0
        · rw [hz, EuclideanDomain.mod_zero]
        · have hlt := hstop.resolve_left ((lc_ne_zero_iff b).mpr hz)
          rw [deg_eq, deg_eq] at hlt
          exact ((Polynomial.mod_eq_self_iff hz).mpr (degree_lt_degree hlt)).symm
      · rename_i hnext
        obtain ⟨hne, hle⟩ := not_or.mp hnext
        have hlt := cancel_degree a b ha ((lc_ne_zero_iff b).mp hne) (le_of_not_gt hle)
        rw [cancel_mod a b]
        apply ih
        intro hc
        exact (natDegree_lt_natDegree hc hlt).trans_le (Nat.le_of_lt_succ (h ha))

/-- Remainder from polynomial long division, including the convention `p % 0 = p`. -/
def rem (a b : List ℚ) : List ℚ := trim (remAux (trim b) (deg a + 1) a)

theorem poly_rem (a b : List ℚ) : poly (rem a b) = poly a % poly b := by
  rw [rem, poly_trim, poly_remAux, poly_trim]
  intro _
  rw [deg_eq]
  exact Nat.lt_succ_self _

end PlanarHgas.DenseRat
