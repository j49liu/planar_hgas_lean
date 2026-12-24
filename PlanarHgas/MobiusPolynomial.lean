import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.WithBot

/-! The rational polynomials for a single summand in the reduction
from ALGSUM to INTSIGN in Theorem 7.6. -/

namespace PlanarHgas
open Polynomial

namespace Mobius

-- A degree bound and the coefficient at the bound, which may vanish.
private def Part (n : ℕ) (a : ℚ) (f : ℝ → ℝ) : Prop :=
  ∃ A : ℚ[X], A.natDegree ≤ n ∧ A.coeff n = a ∧
    ∀ t, (A.map (algebraMap ℚ ℝ)).eval t = f t

variable {m n : ℕ} {a b : ℚ} {f g : ℝ → ℝ}

private theorem Part.add (hf : Part m a f) (hg : Part m b g) :
    Part m (a + b) (fun t => f t + g t) := by
  obtain ⟨A, ha, ca, ea⟩ := hf
  obtain ⟨B, hb, cb, eb⟩ := hg
  refine ⟨A + B, natDegree_add_le_of_degree_le ha hb, ?_, fun t => ?_⟩
  · rw [coeff_add, ca, cb]
  · rw [Polynomial.map_add, eval_add, ea, eb]

private theorem Part.sub (hf : Part m a f) (hg : Part m b g) :
    Part m (a - b) (fun t => f t - g t) := by
  obtain ⟨A, ha, ca, ea⟩ := hf
  obtain ⟨B, hb, cb, eb⟩ := hg
  refine ⟨A - B, (natDegree_sub_le _ _).trans (max_le ha hb), ?_, fun t => ?_⟩
  · rw [coeff_sub, ca, cb]
  · rw [Polynomial.map_sub, eval_sub, ea, eb]

private theorem Part.mul (hf : Part m a f) (hg : Part n b g) :
    Part (m + n) (a * b) (fun t => f t * g t) := by
  obtain ⟨A, ha, ca, ea⟩ := hf
  obtain ⟨B, hb, cb, eb⟩ := hg
  refine ⟨A * B, natDegree_mul_le.trans (Nat.add_le_add ha hb), ?_, fun t => ?_⟩
  · rw [coeff_mul_add_eq_of_natDegree_le ha hb, ca, cb]
  · rw [Polynomial.map_mul, eval_mul, ea, eb]

-- All linear factors here have real top coefficient, so the imaginary
-- part has zero coefficient at the same bound throughout the construction.
private def Pair (n : ℕ) (a : ℚ) (z : ℝ → ℂ) : Prop :=
  Part n a (fun t => (z t).re) ∧ Part n 0 (fun t => (z t).im)

variable {z w : ℝ → ℂ}

private theorem Pair.const (a : ℚ) : Pair 0 a (fun _ => (a : ℂ)) := by
  exact ⟨⟨C a, by simp, by simp, by intro t; simp⟩,
    ⟨0, by simp, by simp, by intro t; simp⟩⟩

private theorem Pair.linear (a b : ℚ) :
    Pair 1 a (fun t => (a : ℂ) * t + Complex.I * b) := by
  refine ⟨⟨C a * X, ?_, ?_, ?_⟩, ⟨C b, ?_, ?_, ?_⟩⟩
  · exact natDegree_mul_le.trans (by simp)
  · simp
  · intro t
    simp
  · simp
  · simp
  · intro t
    simp

private theorem Pair.add (hz : Pair m a z) (hw : Pair m b w) :
    Pair m (a + b) (fun t => z t + w t) := by
  exact ⟨hz.1.add hw.1, by simpa using hz.2.add hw.2⟩

private theorem Pair.mul (hz : Pair m a z) (hw : Pair n b w) :
    Pair (m + n) (a * b) (fun t => z t * w t) := by
  constructor
  · simpa only [Complex.mul_re, zero_mul, sub_zero] using
      (hz.1.mul hw.1).sub (hz.2.mul hw.2)
  · simpa only [Complex.mul_im, zero_mul, mul_zero, add_zero] using
      (hz.1.mul hw.2).add (hz.2.mul hw.1)

private theorem Pair.pow (hz : Pair 1 a z) (k : ℕ) :
    Pair k (a ^ k) (fun t => z t ^ k) := by
  induction k with
  | zero => simpa using Pair.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hz

private theorem Pair.sum (s : Finset ℕ) (c : ℕ → ℚ) (F : ℕ → ℝ → ℂ)
    (h : ∀ k ∈ s, Pair n (c k) (F k)) :
    Pair n (∑ k ∈ s, c k) (fun t => ∑ k ∈ s, F k t) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨0, by simp, by simp, by simp⟩, ⟨0, by simp, by simp, by simp⟩⟩
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

-- Clearing the denominator of p(z/w) at degree n gives a pair with top
-- coefficient p(a) when z and w have leading coefficients a and 1.
private theorem Pair.clear (hz : Pair 1 a z) (hw : Pair 1 1 w)
    (hne : ∀ t, w t ≠ 0) {p : ℚ[X]} (hp : p.natDegree ≤ n) :
    Pair n (p.eval a) (fun t => (p.map (algebraMap ℚ ℂ)).eval (z t / w t) * w t ^ n) := by
  let F (k : ℕ) (t : ℝ) := (p.coeff k : ℂ) * z t ^ k * w t ^ (n - k)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) : Pair n (p.coeff k * a ^ k) (F k) := by
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simpa only [F, one_pow, mul_one, zero_add, Nat.add_sub_of_le hkn] using
      ((Pair.const (p.coeff k)).mul (hz.pow k)).mul (hw.pow (n - k))
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  convert! Pair.sum _ _ _ hterm using 1
  funext t
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hp)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  unfold F
  rw [coeff_map, div_pow, mul_div_assoc', div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc,
    ← pow_sub₀ _ (hne t) hkn]
  simp

-- Rationalization multiplies by the complex conjugate of the denominator.
private theorem Pair.quotient (hz : Pair m a z) (hw : Pair n b w)
    (hb : b ≠ 0) (hne : ∀ t, w t ≠ 0) :
    ∃ A D : ℚ[X], D.natDegree = n + n ∧ A.natDegree ≤ m + n ∧
      (∀ t : ℝ, 0 < (D.map (algebraMap ℚ ℝ)).eval t) ∧
      ∀ t : ℝ, (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t =
        (z t / w t).re := by
  obtain ⟨A, hA, _, eA⟩ := (hz.1.mul hw.1).add (hz.2.mul hw.2)
  obtain ⟨D, hD, cD, eD⟩ := (hw.1.mul hw.1).add (hw.2.mul hw.2)
  have evalD (t) : (D.map (algebraMap ℚ ℝ)).eval t = Complex.normSq (w t) := eD t
  refine ⟨A, D, natDegree_eq_of_le_of_coeff_ne_zero hD ?_, hA, ?_, ?_⟩
  · rw [cD, zero_mul, add_zero]
    exact mul_ne_zero hb hb
  · intro t
    rw [evalD]
    exact Complex.normSq_pos.mpr (hne t)
  · intro t
    rw [eA, evalD, add_div, Complex.div_re]

end Mobius

/-- The Möbius substitution for a single algebraic summand gives a rational
integrand with a positive denominator of degree exactly 2 deg p + 4.
The coefficient p(v) prevents degree loss when clearing denominators. -/
theorem mobius_polynomials (p : ℚ[X]) (u v : ℚ) (hp : p ≠ 0) (hv : p.eval v ≠ 0)
    (h : ∀ t : ℝ, (p.map (algebraMap ℚ ℂ)).eval
      (((v : ℂ) * t + Complex.I * u) / ((t : ℂ) + Complex.I)) ≠ 0) :
    ∃ A D : ℚ[X], D.natDegree = 2 * p.natDegree + 4 ∧
      A.natDegree ≤ 2 * p.natDegree + 2 ∧
      (∀ t : ℝ, 0 < (D.map (algebraMap ℚ ℝ)).eval t) ∧
      ∀ t : ℝ, let x := ((v : ℂ) * t + Complex.I * u) / ((t : ℂ) + Complex.I)
               let P := p.map (algebraMap ℚ ℂ)
               (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t =
                 (x * P.derivative.eval x / P.eval x / ((t : ℂ) + Complex.I) ^ 2).re := by
  let w (t : ℝ) := (t : ℂ) + Complex.I
  have hw : Mobius.Pair 1 1 w := by simpa [w] using Mobius.Pair.linear 1 1
  have hne (t : ℝ) : w t ≠ 0 := by
    intro he
    simpa [w] using congrArg Complex.im he
  -- Clear both p and Xp' at the same degree, including the constant case.
  have hq : (X * p.derivative).natDegree ≤ p.natDegree := by
    apply natDegree_le_natDegree
    rw [mul_comm, degree_mul_X]
    exact Nat.WithBot.add_one_le_of_lt (degree_derivative_lt hp)
  have hz := Mobius.Pair.linear v u
  have hN := hz.clear hw hne hq
  have hM := (hz.clear hw hne (p := p) le_rfl).mul (hw.pow 2)
  obtain ⟨A, D, hD, hA, hpos, heval⟩ := hN.quotient hM (by simpa using hv)
    (fun t => mul_ne_zero (mul_ne_zero (h t) (pow_ne_zero _ (hne t))) (pow_ne_zero _ (hne t)))
  refine ⟨A, D, by omega, by omega, hpos, fun t => ?_⟩
  dsimp only
  rw [heval, Polynomial.map_mul, map_X, eval_mul, eval_X, derivative_map, div_mul_eq_div_div,
    mul_div_mul_right _ _ (pow_ne_zero _ (hne t))]

end PlanarHgas
