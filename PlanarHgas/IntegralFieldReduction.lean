import PlanarHgas.GasReduction
import PlanarHgas.InputChecks
import PlanarHgas.IntegerField

/-! Executable reduction of integer integrals to dense homogeneous
fields. Coefficients are computed in the integers and cast to rationals
only when returning the field. -/

namespace PlanarHgas.IntegralField
open Polynomial DenseRat GasInput

abbrev Output := Σ n : ℕ, (Fin (n+1) → ℚ) × (Fin (n+1) → ℚ)

private def slot (a : List ℤ) (i : ℕ) := a[i]?.getD 0

-- This is the negative of the denominator sign at the origin.
def orientation (d : List ℤ) : ℤ := if 0 < slot d 0 then -1 else 1

/-- Coefficients of −sgn(D(0)) (1 + X²) A, with zero padding. -/
def numerator (a d : List ℤ) (i : ℕ) : ℤ :=
  orientation d * (slot a i + slot (0 :: 0 :: a) i)

private theorem shift (a : List ℤ) : intPoly (0 :: a) = X * intPoly a := by
  rw [intPoly, map_zero, zero_add]

theorem numerator_eq (a d : List ℤ) (i : ℕ) :
    numerator a d i = (C (orientation d) * ((1 + X^2) * intPoly a)).coeff i := by
  rw [coeff_C_mul, add_mul, one_mul, coeff_add, sq, mul_assoc, ← shift, ← shift,
    coeff_intPoly, coeff_intPoly]
  rfl

private theorem orientation_eq (d : List ℤ) :
    (orientation d : ℝ) =
      -(if 0 < ((intPoly d).map (algebraMap ℤ ℝ)).eval 0 then 1 else -1) := by
  rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_intPoly,
    show ∀ z : ℤ, algebraMap ℤ ℝ z = (z : ℝ) from fun _ => rfl]
  unfold orientation slot
  simp only [Int.cast_pos]
  split <;> norm_num

variable {n : ℕ}

private noncomputable def form (a : Fin (n+1) → ℤ) : Component :=
  dense n (fun i => (a i : ℝ))

private theorem form_mulX (a : Fin (n+1) → ℤ) (x y : ℝ) :
    form (n := n+1) (Fin.snoc a 0) x y = x * form a x y := by
  simp only [form, dense]
  rw [Fin.sum_univ_castSucc (n := n+1), Fin.snoc_last, Int.cast_zero, zero_mul, zero_mul,
    add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.snoc_castSucc, Fin.val_castSucc, show n + 1 - i.val = n - i.val + 1 by omega,
    pow_succ]
  ring

private theorem form_mulY (a : Fin (n+1) → ℤ) (x y : ℝ) :
    form (n := n+1) (Fin.cons 0 a) x y = y * form a x y := by
  simp only [form, dense]
  rw [Fin.sum_univ_succ (n := n+1), Fin.cons_zero, Int.cast_zero, zero_mul, zero_mul,
    zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.cons_succ, Fin.val_succ, Nat.add_sub_add_right, pow_succ y]
  ring

/-- The coefficient arrays for xU − yV and yU + xV. -/
def spin (u v : Fin (n+1) → ℤ) : (Fin (n+1+1) → ℚ) × (Fin (n+1+1) → ℚ) :=
  let ux : Fin (n+1+1) → ℤ := Fin.snoc u 0
  let uy : Fin (n+1+1) → ℤ := Fin.cons 0 u
  let vx : Fin (n+1+1) → ℤ := Fin.snoc v 0
  let vy : Fin (n+1+1) → ℤ := Fin.cons 0 v
  (fun i => ((ux i - vy i : ℤ) : ℚ), fun i => ((uy i + vx i : ℤ) : ℚ))

private theorem spin_spec (u v : Fin (n+1) → ℤ) :
    dense (n+1) (realCoeffs (spin u v).1) = spinX (form u) (form v) ∧
    dense (n+1) (realCoeffs (spin u v).2) = spinY (form u) (form v) := by
  constructor
  · funext x y
    rw [spinX, ← form_mulX u, ← form_mulY v]
    simp only [spin, realCoeffs, form, dense, Rat.cast_sub, Rat.cast_intCast, Int.cast_sub,
      sub_mul, Finset.sum_sub_distrib]
  · funext x y
    rw [spinY, ← form_mulY u, ← form_mulX v]
    simp only [spin, realCoeffs, form, dense, Rat.cast_add, Rat.cast_intCast, Int.cast_add,
      add_mul, Finset.sum_add_distrib]

/-- The inverse chart has degree one more than the true denominator degree. -/
def build (a d : List ℤ) : Output :=
  let n := deg (asRat d)
  ⟨n+1, spin (n := n) (fun i => numerator a d i.val) (fun i => slot d i.val)⟩

/-- Invalid encodings map to the linear centre coming from 0/1. -/
def reduce (a d : List ℤ) : Output :=
  if validPair a d then build a d else build [] [1]

private theorem form_numerator (a d : List ℤ) :
    form (n := deg (asRat d)) (fun i => numerator a d i.val) =
      numeratorForm (pair (a,d)).num (pair (a,d)).den := by
  have hdeg : (pair (a,d)).den.natDegree = deg (asRat d) := by
    rw [deg_asRat, IntegralInput.den,
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)]
    rfl
  rw [numeratorForm, hdeg, form, homogenize]
  apply congrArg (dense _)
  funext i
  have hc : ∀ z : ℤ, algebraMap ℤ ℝ z = (z : ℝ) := fun _ => rfl
  rw [numerator_eq, ← hc, ← coeff_map, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow,
    Polynomial.map_X, hc, orientation_eq]
  rfl

private theorem form_denominator (a d : List ℤ) :
    form (n := deg (asRat d)) (fun i => slot d i.val) =
      homogenize (pair (a,d)).den.natDegree (pair (a,d)).den := by
  have hdeg : (pair (a,d)).den.natDegree = deg (asRat d) := by
    rw [deg_asRat, IntegralInput.den,
      natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)]
    rfl
  rw [hdeg, form, homogenize]
  apply congrArg (dense _)
  funext i
  rw [IntegralInput.den, coeff_map, algebraMap_int_eq]
  exact congrArg (fun z : ℤ => (z : ℝ)) (coeff_intPoly d i.val).symm

theorem build_components (a d : List ℤ) :
    let h := build a d
    dense h.1 (realCoeffs h.2.1) = (pair (a,d)).first ∧
      dense h.1 (realCoeffs h.2.2) = (pair (a,d)).second := by
  have h := spin_spec (n := deg (asRat d)) (fun i => numerator a d i.val)
    (fun i => slot d i.val)
  rw [form_numerator a d, form_denominator a d] at h
  exact h

private theorem build_spec {a d : List ℤ} (hv : (pair (a,d)).valid) :
    let q := pair (a,d)
    let h := build a d
    let P := dense h.1 (realCoeffs h.2.1)
    let Q := dense h.1 (realCoeffs h.2.2)
    let F := field P Q
    Odd h.1 ∧ (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q = -2 * q.value ∧
      (GAS F ↔ q.accepts) ∧ (Lyapunov F ↔ 0 ≤ q.value) ∧ (Centre F ↔ q.value = 0) := by
  intro q h P Q F
  have he : Even (deg (asRat d)) := by
    have he := even_natDegree_of_no_real_roots hv.2
    rw [IntegralInput.den, natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective ℤ ℝ)] at he
    rw [deg_asRat]
    exact he
  have ho : Odd h.1 := by
    change Odd (deg (asRat d) + 1)
    exact he.add_odd odd_one
  obtain ⟨hP, hQ⟩ := build_components a d
  obtain ⟨hr, _, hi, _⟩ := intsign_field (IntegralInput.gap hv) hv.2
  obtain ⟨hg, hl, hc⟩ := intsign_tests (IntegralInput.gap hv) hv.2
  unfold F P Q h q
  rw [hP, hQ, IntegralInput.accepts, and_iff_right hv]
  exact ⟨ho, hr, hi, hg, hl, hc⟩

theorem reduce_valid {a d : List ℤ} (hv : (pair (a,d)).valid) :
    let q := pair (a,d)
    let h := reduce a d
    let P := dense h.1 (realCoeffs h.2.1)
    let Q := dense h.1 (realCoeffs h.2.2)
    let F := field P Q
    h.1 = q.D.natDegree + 1 ∧ Odd h.1 ∧ (∀ θ, angular P Q θ ≠ 0) ∧
      turnIntegral P Q = -2 * q.value ∧ (GAS F ↔ q.accepts) ∧
      (Lyapunov F ↔ 0 ≤ q.value) ∧ (Centre F ↔ q.value = 0) := by
  rw [reduce, if_pos ((validPair_spec a d).mpr hv)]
  exact ⟨congrArg (· + 1) (deg_asRat d), build_spec hv⟩

private theorem fallback : (pair ([],[1])).valid ∧ (pair ([],[1])).value = 0 := by
  simp [pair, IntegralInput.valid, IntegralInput.value, IntegralInput.num, IntegralInput.den,
    intPoly]

/-- Every output has odd degree and no invariant ray, including the
centre returned on invalid inputs. -/
theorem reduce_rotates (a d : List ℤ) :
    let h := reduce a d
    Odd h.1 ∧ ∀ θ, angular (dense h.1 (realCoeffs h.2.1))
      (dense h.1 (realCoeffs h.2.2)) θ ≠ 0 := by
  rw [reduce]
  split
  · rename_i h
    have hs := build_spec (a := a) (d := d) ((validPair_spec a d).mp h)
    exact ⟨hs.1, hs.2.1⟩
  · have hs := build_spec fallback.1
    exact ⟨hs.1, hs.2.1⟩

theorem reduce_spec (a d : List ℤ) :
    let h := reduce a d
    0 < h.1 ∧ ((pair (a,d)).accepts ↔ GAS (field
      (dense h.1 (realCoeffs h.2.1)) (dense h.1 (realCoeffs h.2.2)))) := by
  refine ⟨(reduce_rotates a d).1.pos, ?_⟩
  rw [reduce]
  by_cases h : validPair a d = true
  · rw [if_pos h]
    have hv : (pair (a,d)).valid := (validPair_spec a d).mp h
    exact (build_spec hv).2.2.2.1.symm
  · rw [if_neg h]
    have hv : ¬ (pair (a,d)).valid := mt (validPair_spec a d).mpr h
    apply iff_of_false (fun he => hv he.1)
    intro hg
    have ht := ((build_spec fallback.1).2.2.2.1.mp hg).2
    rw [fallback.2] at ht
    exact lt_irrefl _ ht

theorem reduce_degree (a d : List ℤ) : (reduce a d).1 ≤ d.length + 1 := by
  rw [reduce]
  split
  · change deg (asRat d) + 1 ≤ _
    rw [deg_asRat]
    apply Nat.add_le_add_right
    by_contra! h
    have hn : intPoly d ≠ 0 := ne_zero_of_natDegree_gt (Nat.zero_lt_of_lt h)
    have hz := coeff_intPoly d (intPoly d).natDegree
    rw [coeff_natDegree, List.getElem?_eq_none h.le] at hz
    exact leadingCoeff_ne_zero.mpr hn hz
  · change 1 ≤ d.length + 1
    omega

private theorem slot_bound (a : List ℤ) {H : ℤ} (hH : 0 ≤ H)
    (ha : ∀ z ∈ a, |z| ≤ H) (i : ℕ) : |slot a i| ≤ H := by
  rw [slot]
  cases h : a[i]? with
  | none => simpa using hH
  | some z => exact ha z (List.mem_of_getElem? h)

private theorem numerator_bound (a d : List ℤ) {H : ℤ} (hH : 0 ≤ H)
    (ha : ∀ z ∈ a, |z| ≤ H) (i : ℕ) : |numerator a d i| ≤ 2 * H := by
  have hshift : ∀ z ∈ (0 :: 0 :: a), |z| ≤ H := by
    simpa [hH] using ha
  have hσ : |orientation d| = 1 := by unfold orientation; split <;> norm_num
  rw [numerator, abs_mul, hσ, one_mul, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (slot_bound _ hH ha _) (slot_bound _ hH hshift _))

private theorem shift_bounds (u : Fin (n+1) → ℤ) {H : ℤ} (hH : 0 ≤ H)
    (hu : ∀ i, |u i| ≤ H) (i : Fin (n+1+1)) :
    let ux : Fin (n+1+1) → ℤ := Fin.snoc u 0
    let uy : Fin (n+1+1) → ℤ := Fin.cons 0 u
    |ux i| ≤ H ∧ |uy i| ≤ H := by
  dsimp only
  constructor
  · induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, abs_zero] using hH
    | cast i => rw [Fin.snoc_castSucc]; exact hu i
  · induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero, abs_zero] using hH
    | succ i => rw [Fin.cons_succ]; exact hu i

/-- Each pair of rational slots comes from integers of bounded magnitude. -/
def Bounded (h : Output) (H : ℤ) : Prop :=
  ∀ i, ∃ x y : ℤ, h.2.1 i = (x : ℚ) ∧ h.2.2 i = (y : ℚ) ∧ |x| ≤ H ∧ |y| ≤ H

private theorem build_bound (a d : List ℤ) {H J : ℤ} (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (ha : ∀ z ∈ a, |z| ≤ H) (hd : ∀ z ∈ d, |z| ≤ J) :
    Bounded (build a d) (2 * H + J) := by
  intro i
  have hu := shift_bounds (n := deg (asRat d)) (fun k => numerator a d k.val)
    (by omega : 0 ≤ 2 * H) (fun _ => numerator_bound a d hH ha _) i
  have hv := shift_bounds (n := deg (asRat d)) (fun k => slot d k.val)
    hJ (fun _ => slot_bound d hJ hd _) i
  exact ⟨_, _, rfl, rfl, (abs_sub _ _).trans (add_le_add hu.1 hv.2),
    (abs_add_le _ _).trans (add_le_add hu.2 hv.1)⟩

/-- The coefficients grow by at most the two shifted numerator terms
and one denominator term. The unit bound covers the fallback field. -/
theorem reduce_bound (a d : List ℤ) {H J : ℤ} (hH : 0 ≤ H) (hJ : 1 ≤ J)
    (ha : ∀ z ∈ a, |z| ≤ H) (hd : ∀ z ∈ d, |z| ≤ J) :
    Bounded (reduce a d) (2 * H + J) := by
  rw [reduce]
  split
  · exact build_bound a d hH (by omega) ha hd
  · exact build_bound [] [1] hH (by omega) (by simp) (by simpa)

theorem reduce_bits (a d : List ℤ) {τ₁ τ : ℕ}
    (ha : ∀ z ∈ a, |z| ≤ (2 : ℤ)^τ₁) (hd : ∀ z ∈ d, |z| ≤ (2 : ℤ)^τ) :
    Bounded (reduce a d) ((2 : ℤ)^(max τ τ₁ + 2)) := by
  have h := reduce_bound a d (by positivity)
    (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)) ha hd
  have hle : 2 * (2 : ℤ)^τ₁ + 2^τ ≤ 2^(max τ τ₁ + 2) := by
    have h₁ := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (le_max_right τ τ₁)
    have h₂ := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (le_max_left τ τ₁)
    rw [pow_add]
    linarith [show 0 ≤ (2 : ℤ)^(max τ τ₁) by positivity]
  intro i
  obtain ⟨x, y, hx, hy, h₁, h₂⟩ := h i
  exact ⟨x, y, hx, hy, h₁.trans hle, h₂.trans hle⟩

end PlanarHgas.IntegralField
