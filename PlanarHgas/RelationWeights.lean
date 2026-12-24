import PlanarHgas.ProductApprox

/-! Integral weights for the last coordinate of the relation lattice.
One common rational approximation works for all monomials. Bisection
and rounding each contribute at most one half to the error per weight. -/

namespace PlanarHgas.TraceTest
open DenseRat

def weightPrecision (s : Summand) (d b : ℕ) := b + 1 + d + (coarse s + 1)*d

def weightBits (s : Summand) (d b : ℕ) := b + coarse s * d + 1

def weights (s : Summand) (d b : ℕ) : Fin (d+1) → ℤ :=
  let u := approx s (weightPrecision s d b)
  fun i => round ((2 : ℚ)^b * u^i.val)

private theorem rounding (q : ℚ) : |(round q : ℝ) - (q : ℝ)| ≤ 1/2 := by
  rw [abs_sub_comm]
  have h : (↑|q - ↑(round q)| : ℝ) ≤ (↑(1/2:ℚ) : ℝ) := Rat.cast_le.mpr (abs_sub_round q)
  simpa using h

variable {s : Summand} {x : ℝ}

private theorem scaled_pow_error (hx : (labelOf s).represents x)
    (d b : ℕ) (i : Fin (d+1)) :
    let u : ℝ := approx s (weightPrecision s d b)
    |(2 : ℝ)^b * u^i.val - 2^b * x^i.val| ≤ 1/2 := by
  intro u
  let n := weightPrecision s d b
  let M := (2 : ℝ)^(coarse s + 1)
  have hux : |u-x| ≤ 1/(2:ℝ)^n := (approx_spec hx n).le
  have hm : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hx' := coarse_bound hx
  have hu : |u| ≤ M := by
    have he : 1/(2:ℝ)^n ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    unfold M
    rw [pow_succ]
    linarith [abs_sub_abs_le_abs_sub u x, one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := coarse s)]
  have hmax : max |u| |x| ≤ M :=
    max_le hu (hx'.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
  have hi : (i.val : ℝ) ≤ 2^d := by
    exact_mod_cast ((Nat.le_of_lt_succ i.isLt).trans (Nat.lt_two_pow_self (n := d)).le)
  have hpow : max |u| |x| ^ (i.val-1) ≤ M^d :=
    (pow_le_pow_left₀ (by positivity) hmax _).trans (pow_le_pow_right₀ hm (by omega))
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^b)]
  calc
    _ ≤ 2^b * (1/2^n * (2:ℝ)^d * M^d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (abs_pow_sub_pow_le ..).trans ?_
      exact mul_le_mul (mul_le_mul hux hi (by positivity) (by positivity)) hpow
        (by positivity) (by positivity)
    _ = 1/2 := by
      unfold n weightPrecision M
      rw [pow_add, pow_mul, pow_add _ (b+1), pow_succ]
      field_simp

theorem weights_error (hx : (labelOf s).represents x) (d b : ℕ) (i : Fin (d+1)) :
    |(weights s d b i : ℝ) - 2^b * x^i.val| ≤ 1 := by
  let q := (2 : ℚ)^b * approx s (weightPrecision s d b)^i.val
  have hq : |(q : ℝ) - 2^b * x^i.val| ≤ 1/2 := by
    unfold q
    push_cast
    exact scaled_pow_error hx d b i
  change |(round q : ℝ) - 2^b * x^i.val| ≤ 1
  exact (abs_sub_le _ (q : ℝ) _).trans (by linarith [rounding q])

theorem weights_bound (hx : (labelOf s).represents x) (d b : ℕ) (i : Fin (d+1)) :
    |weights s d b i| ≤ (2 : ℤ)^weightBits s d b := by
  have hpow : |(2 : ℝ)^b * x^i.val| ≤ 2^(b + coarse s * d) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^b),abs_pow,pow_add,pow_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_left₀ (abs_nonneg _) (coarse_bound hx) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.le_of_lt_succ i.isLt))
  have he : |(weights s d b i : ℝ)| ≤ (2 : ℝ)^weightBits s d b := by
    rw [weightBits,pow_succ]
    linarith [weights_error hx d b i, abs_sub_abs_le_abs_sub (weights s d b i : ℝ) (2^b*x^i.val),
      one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := b + coarse s * d)]
  exact_mod_cast he

theorem intPoly_eval_ofFn {d : ℕ} (c : Fin (d+1) → ℤ) (x : ℝ) :
    ((intPoly (List.ofFn c)).map (algebraMap ℤ ℝ)).eval x =
      ∑ i, (c i : ℝ) * x^i.val := by
  rw [map_intPoly,List.map_ofFn,poly_eval]
  apply Fintype.sum_equiv (finCongr List.length_ofFn)
  intro i
  rw [List.get_ofFn]
  simp

/-- The last lattice coordinate approximates the scaled polynomial
value, with error at most the sum of the coefficient magnitudes. -/
theorem weights_error_sum (hx : (labelOf s).represents x)
    {d : ℕ} (b : ℕ) (c : Fin (d+1) → ℤ) :
    |((∑ i, c i * weights s d b i : ℤ) : ℝ) -
      2^b * ((intPoly (List.ofFn c)).map (algebraMap ℤ ℝ)).eval x| ≤
      ∑ i, |(c i : ℝ)| := by
  rw [intPoly_eval_ofFn,Int.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [Int.cast_mul,mul_left_comm ((2:ℝ)^b),← mul_sub,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (weights_error hx d b i)

theorem weights_total_error (hx : (labelOf s).represents x)
    {d : ℕ} (b : ℕ) (c : Fin (d+1) → ℤ) {t : ℕ} (hc : ∀ i, |c i| ≤ (2 : ℤ)^t) :
    |((∑ i, c i * weights s d b i : ℤ) : ℝ) -
      2^b * ((intPoly (List.ofFn c)).map (algebraMap ℤ ℝ)).eval x| ≤
      ((d:ℝ)+1) * (2:ℝ)^t := by
  apply (weights_error_sum hx b c).trans
  calc
    _ ≤ ∑ _i : Fin (d+1), (2:ℝ)^t :=
      Finset.sum_le_sum (fun i _ => by exact_mod_cast hc i)
    _ = _ := by simp

end PlanarHgas.TraceTest
