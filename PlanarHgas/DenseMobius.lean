import PlanarHgas.DenseHermiteLinear
import PlanarHgas.MobiusIntegral

/-!
# Dense rational polynomials for the Möbius substitution

A pair of coefficient lists represents the real and imaginary parts of a
polynomial over the Gaussian rationals. We track a degree bound and the
coefficient at that bound, even if it vanishes, while clearing the powers
of the common linear denominator.
-/

namespace PlanarHgas.DenseRat.Mobius

open Polynomial

abbrev Gauss := List ℚ × List ℚ

def plus (p q : Gauss) : Gauss := (add p.1 q.1, add p.2 q.2)

def times (p q : Gauss) : Gauss :=
  (sub (mul p.1 q.1) (mul p.2 q.2), add (mul p.1 q.2) (mul p.2 q.1))

def const (a : ℚ) : Gauss := ([a], [])

def linear (a b : ℚ) : Gauss := ([0,a], [b])

def power (p : Gauss) : ℕ → Gauss
  | 0 => const 1
  | n + 1 => times (power p n) p

def sumTo (p : ℕ → Gauss) : ℕ → Gauss
  | 0 => ([], [])
  | n + 1 => plus (sumTo p n) (p n)

def pull (a : List ℚ) (n : ℕ) (z w : Gauss) : Gauss :=
  sumTo (fun k => times (times (const (a[k]?.getD 0)) (power z k)) (power w (n - k))) (n + 1)

def dot (p q : Gauss) : List ℚ := add (mul p.1 q.1) (mul p.2 q.2)

/-- The real part of the logarithmic kernel, in rational polynomial form. -/
def kernel (a : List ℚ) (u v : ℚ) : List ℚ × List ℚ :=
  let n := deg a
  let z := linear v u
  let w := linear 1 1
  let N := pull (0 :: deriv a) n z w
  let M := times (pull a n z w) (power w 2)
  (dot N M, dot M M)

private structure Part (p : List ℚ) (n : ℕ) (a : ℝ) (f : ℝ → ℝ) : Prop where
  bound : (poly p).natDegree ≤ n
  top : (poly p).coeff n = a
  value : ∀ t, (poly p).eval t = f t

private def Spec (p : Gauss) (n : ℕ) (a : ℝ) (z : ℝ → ℂ) : Prop :=
  Part p.1 n a (fun t => (z t).re) ∧ Part p.2 n 0 (fun t => (z t).im)

variable {m n : ℕ} {a b : ℝ} {f g : ℝ → ℝ} {p q : List ℚ}
  {P Q : Gauss} {z w : ℝ → ℂ}

private theorem Part.plus (hp : Part p m a f) (hq : Part q m b g) :
    Part (add p q) m (a + b) (fun t => f t + g t) := by
  constructor
  · rw [poly_add]
    exact natDegree_add_le_of_degree_le hp.bound hq.bound
  · rw [poly_add, coeff_add, hp.top, hq.top]
  · intro t
    rw [poly_add, eval_add, hp.value, hq.value]

private theorem Part.minus (hp : Part p m a f) (hq : Part q m b g) :
    Part (sub p q) m (a - b) (fun t => f t - g t) := by
  constructor
  · rw [poly_sub]
    exact (natDegree_sub_le _ _).trans (max_le hp.bound hq.bound)
  · rw [poly_sub, coeff_sub, hp.top, hq.top]
  · intro t
    rw [poly_sub, eval_sub, hp.value, hq.value]

private theorem Part.times (hp : Part p m a f) (hq : Part q n b g) :
    Part (mul p q) (m + n) (a * b) (fun t => f t * g t) := by
  constructor
  · rw [poly_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add hp.bound hq.bound)
  · rw [poly_mul, coeff_mul_add_eq_of_natDegree_le hp.bound hq.bound, hp.top, hq.top]
  · intro t
    rw [poly_mul, eval_mul, hp.value, hq.value]

private theorem Spec.plus (hP : Spec P m a z) (hQ : Spec Q m b w) :
    Spec (plus P Q) m (a + b) (fun t => z t + w t) := by
  exact ⟨hP.1.plus hQ.1, by simpa only [zero_add] using hP.2.plus hQ.2⟩

private theorem Spec.times (hP : Spec P m a z) (hQ : Spec Q n b w) :
    Spec (times P Q) (m + n) (a * b) (fun t => z t * w t) := by
  constructor
  · simpa only [Complex.mul_re, zero_mul, sub_zero] using
      (hP.1.times hQ.1).minus (hP.2.times hQ.2)
  · simpa only [Complex.mul_im, zero_mul, mul_zero, add_zero] using
      (hP.1.times hQ.2).plus (hP.2.times hQ.1)

private theorem Spec.const (c : ℚ) : Spec (const c) 0 c (fun _ => (c : ℂ)) := by
  refine ⟨⟨?_, ?_, fun t => ?_⟩, ⟨?_, ?_, fun t => ?_⟩⟩ <;>
    simp [Mobius.const, poly_cons]

private theorem Spec.linear (c d : ℚ) :
    Spec (linear c d) 1 c (fun t => (c : ℂ) * t + Complex.I * d) := by
  have hlin : poly [0,c] = C (c : ℝ) * X := by
    rw [poly_cons, poly_cons, poly_nil, mul_zero, add_zero, Rat.cast_zero, map_zero,
      zero_add, mul_comm]
  refine ⟨⟨?_, ?_, fun t => ?_⟩, ⟨?_, ?_, fun t => ?_⟩⟩
  · change (poly [0,c]).natDegree ≤ 1
    rw [hlin]
    exact natDegree_mul_le.trans (by simp)
  · simp [Mobius.linear, hlin]
  · simp [Mobius.linear, hlin]
  · simp [Mobius.linear, poly_cons]
  · simp [Mobius.linear, poly_cons]
  · simp [Mobius.linear, poly_cons]

private theorem Spec.power (hP : Spec P 1 a z) (k : ℕ) :
    Spec (power P k) k (a ^ k) (fun t => z t ^ k) := by
  induction k with
  | zero => simpa [Mobius.power] using Spec.const 1
  | succ k ih => simpa only [Mobius.power, pow_succ] using ih.times hP

private theorem Spec.sumTo (C : ℕ → Gauss) (k : ℕ) (c : ℕ → ℝ) (F : ℕ → ℝ → ℂ)
    (h : ∀ i < k, Spec (C i) n (c i) (F i)) :
    Spec (sumTo C k) n (∑ i ∈ Finset.range k, c i)
      (fun t => ∑ i ∈ Finset.range k, F i t) := by
  induction k with
  | zero =>
    simp only [Mobius.sumTo, Finset.range_zero, Finset.sum_empty]
    exact ⟨⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩⟩
  | succ k ih =>
    simp only [Mobius.sumTo, Finset.sum_range_succ]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).plus (h k (Nat.lt_succ_self k))

private theorem Spec.pull (hz : Spec P 1 a z) (hw : Spec Q 1 1 w)
    (hne : ∀ t, w t ≠ 0) (hp : (poly p).natDegree ≤ n) :
    Spec (pull p n P Q) n ((poly p).eval a)
      (fun t => ((poly p).map (algebraMap ℝ ℂ)).eval (z t / w t) * w t ^ n) := by
  let F (k : ℕ) (t : ℝ) := ((poly p).coeff k : ℂ) * z t ^ k * w t ^ (n - k)
  let T (k : ℕ) := Mobius.times
    (Mobius.times (Mobius.const (p[k]?.getD 0)) (Mobius.power P k)) (Mobius.power Q (n - k))
  have ht (k : ℕ) (hk : k < n + 1) :
      Spec (T k) n ((poly p).coeff k * a ^ k) (F k) := by
    simpa only [T, F, coeff_poly, Complex.ofReal_ratCast, one_pow, mul_one, zero_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ hk)] using
      ((Spec.const (p[k]?.getD 0)).times (hz.power k)).times (hw.power (n - k))
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  convert! Spec.sumTo T (n + 1) _ F ht using 1
  funext t
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hp)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  unfold F
  rw [coeff_map, div_pow, mul_div_assoc', div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc,
    ← pow_sub₀ _ (hne t) hkn]
  simp

private theorem Spec.dot (hz : Spec P m a z) (hw : Spec Q n b w) :
    Part (dot P Q) (m + n) (a * b)
      (fun t => (z t).re * (w t).re + (z t).im * (w t).im) := by
  simpa only [zero_mul, add_zero] using (hz.1.times hw.1).plus (hz.2.times hw.2)

private theorem Spec.rationalize (hz : Spec P m a z) (hw : Spec Q n b w)
    (hb : b ≠ 0) (hne : ∀ t, w t ≠ 0) :
    (poly (Mobius.dot Q Q)).natDegree = n + n ∧
    (poly (Mobius.dot P Q)).natDegree ≤ m + n ∧
    (∀ t, 0 < (poly (Mobius.dot Q Q)).eval t) ∧
    ∀ t, (poly (Mobius.dot P Q)).eval t / (poly (Mobius.dot Q Q)).eval t = (z t / w t).re := by
  have hD := hw.dot hw
  have hA := hz.dot hw
  have hval (t) : (poly (Mobius.dot Q Q)).eval t = Complex.normSq (w t) := hD.value t
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero hD.bound ?_, hA.bound, ?_, ?_⟩
  · rw [hD.top]
    exact mul_ne_zero hb hb
  · intro t
    rw [hval]
    exact Complex.normSq_pos.mpr (hne t)
  · intro t
    rw [hA.value, hval, add_div, Complex.div_re]

/-- Exact degree, positivity and pointwise value of the two lists produced
by the Möbius substitution and rationalization. -/
theorem kernel_spec (p : List ℚ) (u v : ℚ) (hp : poly p ≠ 0)
    (hv : (poly p).eval (v : ℝ) ≠ 0)
    (h : ∀ t, ((poly p).map (algebraMap ℝ ℂ)).eval (circlePoint u v t) ≠ 0) :
    let k := kernel p u v
    (poly k.2).natDegree = 2 * (poly p).natDegree + 4 ∧
    (poly k.1).natDegree ≤ 2 * (poly p).natDegree + 2 ∧
    (∀ t, 0 < (poly k.2).eval t) ∧
    ∀ t, (poly k.1).eval t / (poly k.2).eval t =
      (rootKernel ((poly p).map (algebraMap ℝ ℂ)) u v t).re := by
  let w (t : ℝ) := (t : ℂ) + Complex.I
  have hw : Spec (linear 1 1) 1 1 w := by simpa [w] using Spec.linear 1 1
  have hne (t : ℝ) : w t ≠ 0 := circle_den_ne t
  have hq : (poly (0 :: deriv p)).natDegree ≤ (poly p).natDegree := by
    rw [poly_cons, Rat.cast_zero, map_zero, zero_add, poly_deriv]
    apply natDegree_le_natDegree
    rw [mul_comm, degree_mul_X]
    exact Nat.WithBot.add_one_le_of_lt (degree_derivative_lt hp)
  have hz := Spec.linear v u
  have hN := hz.pull hw hne hq
  have hM := (hz.pull hw hne (p := p) le_rfl).times (hw.power 2)
  simp only [circlePoint, Complex.ofReal_ratCast] at h
  obtain ⟨hD, hA, hpos, heval⟩ := hN.rationalize hM (by simpa using hv)
    (fun t => mul_ne_zero (mul_ne_zero (h t) (pow_ne_zero _ (hne t))) (pow_ne_zero _ (hne t)))
  dsimp only [kernel]
  rw [deg_eq]
  refine ⟨hD.trans (by omega), hA.trans (by omega), hpos, fun t => ?_⟩
  rw [heval, poly_cons, Rat.cast_zero, map_zero, zero_add, poly_deriv,
    Polynomial.map_mul, map_X, eval_mul, eval_X, ← derivative_map, div_mul_eq_div_div,
    mul_div_mul_right _ _ (pow_ne_zero _ (hne t))]
  simp only [rootKernel, circlePoint, Complex.ofReal_ratCast, w]

end PlanarHgas.DenseRat.Mobius
