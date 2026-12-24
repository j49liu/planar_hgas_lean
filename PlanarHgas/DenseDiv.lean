import PlanarHgas.DenseRat
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Division and removal of repeated factors in dense rational polynomials

The gcd is the last nonzero remainder of the Euclidean algorithm, with the
same choice of unit as `EuclideanDomain.gcd`. The square-free part of a
nonzero polynomial has each of its complex roots with multiplicity one.
-/

namespace PlanarHgas.DenseRat

open Polynomial

/-- The next term in the quotient, from the leading terms of the two polynomials. -/
private def term (a b : List ℚ) : List ℚ := shift (deg a - deg b) [lc a / lc b]

private theorem poly_term (a b : List ℚ) :
    poly (term a b) = C ((poly a).leadingCoeff / (poly b).leadingCoeff) *
      X ^ ((poly a).natDegree - (poly b).natDegree) := by
  rw [term, poly_shift, poly_cons, poly_nil, mul_zero, add_zero, deg_eq, deg_eq,
    Rat.cast_div, lc_eq, lc_eq, mul_comm]

private theorem term_degree (a b : List ℚ) (ha : poly a ≠ 0) (hb : poly b ≠ 0)
    (hle : deg b ≤ deg a) :
    (poly (sub a (mul (term a b) b))).degree < (poly a).degree := by
  rw [deg_eq, deg_eq] at hle
  have hq := div_ne_zero (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hb)
  have hm := mul_ne_zero (C_ne_zero.mpr hq)
    (pow_ne_zero ((poly a).natDegree - (poly b).natDegree) (X_ne_zero (R := ℝ)))
  rw [poly_sub, poly_mul, poly_term]
  apply degree_sub_lt _ ha
  · rw [leadingCoeff_mul, leadingCoeff_C_mul_X_pow,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hb)]
  · rw [degree_eq_natDegree ha, degree_eq_natDegree (mul_ne_zero hm hb),
      natDegree_mul hm hb, natDegree_C_mul_X_pow _ _ hq, Nat.sub_add_cancel hle]

private def quotAux (b : List ℚ) : ℕ → List ℚ → List ℚ
  | 0, _ => []
  | n + 1, a =>
    if lc a = 0 ∨ deg a < deg b then []
    else
      let q := term a b
      add q (quotAux b n (sub a (mul q b)))

private theorem quotAux_spec (b : List ℚ) (hb : poly b ≠ 0) (n : ℕ) (a : List ℚ)
    (h : poly a ≠ 0 → (poly a).natDegree < n) :
    poly b * poly (quotAux b n a) + poly a % poly b = poly a := by
  induction n generalizing a with
  | zero =>
    have ha : poly a = 0 := by
      by_contra hn
      exact Nat.not_lt_zero _ (h hn)
    simp [quotAux, ha]
  | succ n ih =>
    rw [quotAux]
    split
    · rename_i hstop
      rw [poly_nil, mul_zero, zero_add]
      rcases hstop with hz | hlt
      · simp [(lc_eq_zero_iff a).mp hz]
      · rw [deg_eq, deg_eq] at hlt
        exact (mod_eq_self_iff hb).mpr (degree_lt_degree hlt)
    · rename_i hnext
      obtain ⟨hne, hle⟩ := not_or.mp hnext
      have ha := (lc_ne_zero_iff a).mp hne
      have hlt := term_degree a b ha hb (le_of_not_gt hle)
      have hrec := ih (sub a (mul (term a b) b))
        (fun hc => (natDegree_lt_natDegree hc hlt).trans_le (Nat.le_of_lt_succ (h ha)))
      have hm : poly a % poly b = poly (sub a (mul (term a b) b)) % poly b := by
        apply Polynomial.mod_eq_of_dvd_sub
        rw [poly_sub, poly_mul, sub_sub_cancel]
        exact dvd_mul_left _ _
      rw [poly_add, mul_add, add_assoc, hm, hrec, poly_sub, poly_mul]
      ring

/-- Polynomial quotient with the convention `p / 0 = 0`. -/
def quot (a b : List ℚ) : List ℚ :=
  if lc b = 0 then [] else quotAux (trim b) (deg a + 1) a

theorem poly_quot (a b : List ℚ) : poly (quot a b) = poly a / poly b := by
  rw [quot]
  split
  · rename_i hz
    rw [(lc_eq_zero_iff b).mp hz, EuclideanDomain.div_zero, poly_nil]
  · rename_i hne
    have hb := (lc_ne_zero_iff b).mp hne
    have h := quotAux_spec (trim b) (by rwa [poly_trim]) (deg a + 1) a
      (fun _ => by rw [deg_eq]; exact Nat.lt_succ_self _)
    rw [poly_trim] at h
    exact mul_left_cancel₀ hb (add_right_cancel (h.trans (EuclideanDomain.div_add_mod _ _).symm))

private def gcdAux : ℕ → List ℚ → List ℚ → List ℚ
  | 0, _, b => b
  | n + 1, a, b => if lc a = 0 then b else gcdAux n (rem b a) a

private theorem poly_gcdAux (n : ℕ) (a b : List ℚ)
    (h : poly a ≠ 0 → (poly a).natDegree < n) :
    poly (gcdAux n a b) = EuclideanDomain.gcd (poly a) (poly b) := by
  induction n generalizing a b with
  | zero =>
    have ha : poly a = 0 := by
      by_contra hn
      exact Nat.not_lt_zero _ (h hn)
    rw [gcdAux, ha, EuclideanDomain.gcd_zero_left]
  | succ n ih =>
    rw [gcdAux]
    split
    · rename_i hz
      rw [(lc_eq_zero_iff a).mp hz, EuclideanDomain.gcd_zero_left]
    · rename_i hne
      have ha := (lc_ne_zero_iff a).mp hne
      rw [EuclideanDomain.gcd_val, ← poly_rem]
      apply ih
      rw [poly_rem]
      intro hr
      exact (natDegree_lt_natDegree hr (degree_mod_lt _ ha)).trans_le (Nat.le_of_lt_succ (h ha))

/-- Euclidean gcd, with both inputs allowed to be zero. -/
def gcd (a b : List ℚ) : List ℚ := trim (gcdAux (deg a + 1) a b)

theorem poly_gcd (a b : List ℚ) :
    poly (gcd a b) = EuclideanDomain.gcd (poly a) (poly b) := by
  rw [gcd, poly_trim, poly_gcdAux]
  intro _
  rw [deg_eq]
  exact Nat.lt_succ_self _

/-- A polynomial is separable exactly when its gcd with its derivative is a unit. -/
def separable (a : List ℚ) : Bool :=
  let g := gcd a (deriv a)
  decide (lc g ≠ 0 ∧ deg g = 0)

theorem separable_iff (a : List ℚ) : separable a = true ↔ (poly a).Separable := by
  simp only [separable, decide_eq_true_eq, lc_ne_zero_iff, deg_eq, poly_gcd, poly_deriv,
    Polynomial.Separable, ← EuclideanDomain.gcd_isUnit_iff]
  generalize EuclideanDomain.gcd (poly a) (derivative (poly a)) = g
  by_cases hg : g = 0
  · simp [hg]
  · rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hg, and_iff_right hg]
    simp

theorem separable_iff_complex (a : List ℚ) :
    separable a = true ↔ ((poly a).map (algebraMap ℝ ℂ)).Separable := by
  rw [Polynomial.separable_map, separable_iff]

theorem separable_iff_squarefree (a : List ℚ) :
    separable a = true ↔ Squarefree (poly a) :=
  (separable_iff a).trans PerfectField.separable_iff_squarefree

/-- Remove repeated factors by dividing by the gcd with the derivative.
Zero maps to zero, so its zero set is also preserved. -/
def squarefreePart (a : List ℚ) : List ℚ := quot a (gcd a (deriv a))

theorem poly_squarefreePart (a : List ℚ) :
    poly (squarefreePart a) = poly a / EuclideanDomain.gcd (poly a) (poly a).derivative := by
  rw [squarefreePart, poly_quot, poly_gcd, poly_deriv]

theorem gcd_mul_squarefreePart (a : List ℚ) :
    EuclideanDomain.gcd (poly a) (poly a).derivative * poly (squarefreePart a) = poly a := by
  rw [poly_squarefreePart]
  by_cases hp : poly a = 0
  · rw [hp, EuclideanDomain.zero_div, mul_zero]
  · have hg : EuclideanDomain.gcd (poly a) (poly a).derivative ≠ 0 :=
      fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
    exact EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left _ _)

theorem squarefreePart_eq_zero_iff (a : List ℚ) : poly (squarefreePart a) = 0 ↔ poly a = 0 := by
  constructor
  · intro h
    have hf := gcd_mul_squarefreePart a
    rw [h, mul_zero] at hf
    exact hf.symm
  · intro h
    rw [poly_squarefreePart, h, EuclideanDomain.zero_div]

theorem squarefreePart_dvd (a : List ℚ) : poly (squarefreePart a) ∣ poly a :=
  ⟨_, (gcd_mul_squarefreePart a).symm.trans (mul_comm _ _)⟩

theorem natDegree_squarefreePart_le (a : List ℚ) :
    (poly (squarefreePart a)).natDegree ≤ (poly a).natDegree := by
  by_cases h : poly a = 0
  · rw [(squarefreePart_eq_zero_iff a).mpr h, h]
  · exact natDegree_le_of_dvd (squarefreePart_dvd a) h

theorem deg_squarefreePart_le (a : List ℚ) : deg (squarefreePart a) ≤ deg a := by
  rw [deg_eq, deg_eq]
  exact natDegree_squarefreePart_le a

-- If a root of p has multiplicity m > 0, the derivative has multiplicity m − 1.
-- The common factor has exactly this multiplicity, leaving one copy in q.
private theorem multiplicity_of_gcd_factor {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {p q : K[X]} (hp : p ≠ 0) (hf : EuclideanDomain.gcd p p.derivative * q = p) (x : K) :
    q.rootMultiplicity x = min 1 (p.rootMultiplicity x) := by
  let g := EuclideanDomain.gcd p p.derivative
  have hprod : g * q ≠ 0 := hf.trans_ne hp
  have hsum := rootMultiplicity_mul (x := x) hprod
  change g * q = p at hf
  rw [hf] at hsum
  by_cases hx : p.IsRoot x
  · have hpos := (rootMultiplicity_pos hp).mpr hx
    have hder : p.derivative ≠ 0 := by
      intro hd
      have hc := eq_C_of_derivative_eq_zero hd
      rw [IsRoot.def, hc, eval_C] at hx
      exact hp (hc.trans (by rw [hx, map_zero]))
    have hg := (mul_ne_zero_iff.mp hprod).1
    have hlow : p.rootMultiplicity x - 1 ≤ g.rootMultiplicity x := by
      apply (le_rootMultiplicity_iff hg).mpr
      apply EuclideanDomain.dvd_gcd
      · exact (le_rootMultiplicity_iff hp).mp (Nat.sub_le _ _)
      · exact pow_sub_one_dvd_derivative_of_pow_dvd (p.pow_rootMultiplicity_dvd x)
    have hupp : g.rootMultiplicity x ≤ p.derivative.rootMultiplicity x :=
      (le_rootMultiplicity_iff hder).mpr
        ((g.pow_rootMultiplicity_dvd x).trans (EuclideanDomain.gcd_dvd_right _ _))
    rw [derivative_rootMultiplicity_of_root hx] at hupp
    omega
  · rw [rootMultiplicity_eq_zero hx] at hsum ⊢
    omega

/-- Over any field extension of the reals, the multiplicities are capped at one. -/
theorem rootMultiplicity_squarefreePart_map (a : List ℚ) {K : Type*} [Field K] [CharZero K]
    (f : ℝ →+* K) (x : K) :
    ((poly (squarefreePart a)).map f).rootMultiplicity x =
      min 1 (((poly a).map f).rootMultiplicity x) := by
  classical
  by_cases hp : poly a = 0
  · simp [(squarefreePart_eq_zero_iff a).mpr hp, hp]
  · have hf := congrArg (Polynomial.map f) (gcd_mul_squarefreePart a)
    rw [Polynomial.map_mul, ← Polynomial.gcd_map, ← derivative_map] at hf
    exact multiplicity_of_gcd_factor (Polynomial.map_ne_zero hp) hf x

/-- Removal of repeated factors preserves the zero set in every field extension. -/
theorem squarefreePart_roots_map (a : List ℚ) {K : Type*} [Field K] [CharZero K]
    (f : ℝ →+* K) (x : K) :
    ((poly (squarefreePart a)).map f).eval x = 0 ↔ ((poly a).map f).eval x = 0 := by
  by_cases hp : poly a = 0
  · rw [(squarefreePart_eq_zero_iff a).mpr hp, hp]
  · have hq := (squarefreePart_eq_zero_iff a).not.mpr hp
    rw [← IsRoot.def, ← IsRoot.def, ← rootMultiplicity_pos (Polynomial.map_ne_zero hq),
      ← rootMultiplicity_pos (Polynomial.map_ne_zero hp), rootMultiplicity_squarefreePart_map,
      lt_min_iff, and_iff_right Nat.zero_lt_one]

theorem squarefreePart_roots (a : List ℚ) (x : ℝ) :
    (poly (squarefreePart a)).eval x = 0 ↔ (poly a).eval x = 0 := by
  simpa only [Polynomial.map_id] using squarefreePart_roots_map a (RingHom.id ℝ) x

/-- For nonzero input the square-free part has no repeated roots over the complex numbers. -/
theorem separable_squarefreePart_complex {a : List ℚ} (ha : poly a ≠ 0) :
    ((poly (squarefreePart a)).map (algebraMap ℝ ℂ)).Separable := by
  have hq := (squarefreePart_eq_zero_iff a).not.mpr ha
  rw [← nodup_roots_iff_of_splits (Polynomial.map_ne_zero hq) (IsAlgClosed.splits _),
    Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots, rootMultiplicity_squarefreePart_map]
  exact min_le_left _ _

theorem separable_squarefreePart {a : List ℚ} (ha : poly a ≠ 0) :
    (poly (squarefreePart a)).Separable :=
  (Polynomial.separable_map (algebraMap ℝ ℂ)).mp (separable_squarefreePart_complex ha)

theorem squarefree_squarefreePart {a : List ℚ} (ha : poly a ≠ 0) :
    Squarefree (poly (squarefreePart a)) := (separable_squarefreePart ha).squarefree

theorem separable_squarefreePart_iff (a : List ℚ) :
    separable (squarefreePart a) = true ↔ lc a ≠ 0 := by
  rw [separable_iff, lc_ne_zero_iff]
  exact ⟨fun hs => (squarefreePart_eq_zero_iff a).not.mp hs.ne_zero, separable_squarefreePart⟩

end PlanarHgas.DenseRat
