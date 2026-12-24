import PlanarHgas.RatSize
import PlanarHgas.SampleLabel

/-!
# Heights of evaluations at Gaussian rational centers

One denominator clears both coordinates of a center. Its nth power
therefore clears both coordinates of every degree-n evaluation. The
norm bound then controls the reduced numerators.
-/

namespace PlanarHgas.Subdivision

open Polynomial DenseRat Newton

private def Clears (b : ℤ) (z : ℂ) : Prop :=
  ∃ r i : ℤ, (b : ℝ)*z.re = r ∧ (b : ℝ)*z.im = i

variable {b e : ℤ} {z w : ℂ} {n k m τ : ℕ} {c : Point}

private theorem Clears.mul (hz : Clears b z) (hw : Clears e w) : Clears (b*e) (z*w) := by
  obtain ⟨x,y,hx,hy⟩ := hz
  obtain ⟨u,v,hu,hv⟩ := hw
  refine ⟨x*u-y*v,x*v+y*u,?_,?_⟩ <;>
    simp only [Complex.mul_re, Complex.mul_im] <;>
    push_cast <;> rw [← hx, ← hy, ← hu, ← hv] <;> ring

private theorem Clears.pow (hz : Clears b z) (j : ℕ) : Clears (b^j) (z^j) := by
  induction j with
  | zero => exact ⟨1,0,by simp,by simp⟩
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul hz

private theorem Clears.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ j ∈ s, Clears b (f j)) : Clears b (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x,y,hx,hy⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨u,v,hu,hv⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨x+u,y+v,by rw [Finset.sum_insert hj,Complex.add_re,mul_add,hx,hu,Int.cast_add],
      by rw [Finset.sum_insert hj,Complex.add_im,mul_add,hy,hv,Int.cast_add]⟩

private theorem Clears.eval (hz : Clears b z) (P : ℤ[X]) (hp : P.natDegree ≤ n) :
    Clears (b^n) ((P.map (algebraMap ℤ ℂ)).eval z) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hp))]
  apply Clears.sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hc : Clears (b^(n-j)) ((P.map (algebraMap ℤ ℂ)).coeff j) := by
    rw [coeff_map]
    change Clears _ (P.coeff j : ℂ)
    exact ⟨b^(n-j) * P.coeff j,0,by simp,by simp⟩
  simpa only [← pow_add, Nat.sub_add_cancel hj'] using hc.mul (hz.pow j)

private theorem coord_size {q : ℚ} (hb : b ≠ 0) (hb' : |b| ≤ (2 : ℤ)^m)
    (hq : |(q : ℝ)| ≤ (2 : ℝ)^k) {r : ℤ} (hr : (b : ℝ)*q = r) : Sized (m+k+1) q := by
  have he : q = (r : ℚ) / b := by
    apply (eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast hr
  have ht : |(r : ℝ)| ≤ (2 : ℝ)^(m+k) := by
    rw [← hr, abs_mul, pow_add]
    exact mul_le_mul (by exact_mod_cast hb') hq (abs_nonneg _) (by positivity)
  have hsize {a : ℤ} {t : ℕ} (ha : |a| ≤ (2 : ℤ)^t) : a.natAbs.size ≤ t+1 := by
    rw [← Int.natCast_natAbs] at ha
    exact (Nat.size_le_size (by exact_mod_cast ha : a.natAbs ≤ 2^t)).trans_eq Nat.size_pow
  rw [he]
  exact Sized.of_frac hb (hsize (by exact_mod_cast ht)) ((hsize hb').trans (by omega))

private theorem point_clears (hx : Sized m c.1) (hy : Sized m c.2) :
    ∃ b : ℤ, b ≠ 0 ∧ |b| ≤ (2 : ℤ)^(2*m) ∧ Clears b (embed c) := by
  let b := (c.1.den : ℤ) * c.2.den
  have h (q : ℚ) : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
  refine ⟨b, mul_ne_zero (by exact_mod_cast c.1.den_ne_zero)
    (by exact_mod_cast c.2.den_ne_zero), ?_, c.1.num * c.2.den, c.1.den * c.2.num, ?_, ?_⟩
  · unfold b
    rw [abs_mul, Int.abs_natCast, Int.abs_natCast, two_mul, pow_add]
    exact_mod_cast Nat.mul_le_mul (Nat.size_le.mp hx.2).le (Nat.size_le.mp hy.2).le
  · unfold b
    rw [embed_re, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      mul_right_comm, h]
  · unfold b
    rw [embed_im, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_assoc, h]

private theorem point_norm (hx : Sized m c.1) (hy : Sized m c.2) :
    ‖embed c‖ ≤ (2 : ℝ)^(m+1) := by
  have h (q : ℚ) (hq : Sized m q) : |(q : ℝ)| ≤ (2 : ℝ)^m := by
    rw [Rat.cast_def, abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
    apply (div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)).trans
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast (Nat.size_le.mp hq.1).le
  rw [pow_succ, mul_two]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h _ hx) (h _ hy))

private theorem eval_norm {P : ℤ[X]} (hp : P.natDegree ≤ n)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ)^τ) (hz : ‖z‖ ≤ (2 : ℝ)^m) :
    ‖(P.map (algebraMap ℤ ℂ)).eval z‖ ≤ (2 : ℝ)^(n + τ + m*n) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), (2 : ℝ)^τ * (2^m)^n := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (coeff_size hc i) ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        pow_add _ (n+τ), pow_add _ n, pow_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n)))) (by positivity)

def evalBits (n τ m : ℕ) := 2*m*n + (n + τ + (m+1)*n) + 1

theorem point_eval_size {P : ℤ[X]} (hp : P.natDegree ≤ n)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ)^τ)
    (hx : Sized m c.1) (hy : Sized m c.2) {v : Point}
    (he : embed v = (P.map (algebraMap ℤ ℂ)).eval (embed c)) :
    Sized (evalBits n τ m) v.1 ∧ Sized (evalBits n τ m) v.2 := by
  obtain ⟨b,hb,hb',hbz⟩ := point_clears hx hy
  have hpow : |b^n| ≤ (2 : ℤ)^(2*m*n) := by
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hb' _
  have h := hbz.eval P hp
  have hn := eval_norm hp hc (point_norm hx hy)
  rw [← he] at h hn
  obtain ⟨u,w,hu,hw⟩ := h
  exact ⟨coord_size (pow_ne_zero _ hb) hpow ((Complex.abs_re_le_norm _).trans hn) hu,
    coord_size (pow_ne_zero _ hb) hpow ((Complex.abs_im_le_norm _).trans hn) hw⟩

private theorem derivative_coeff_size {P : ℤ[X]} (hp : P.natDegree ≤ n)
    (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ)^τ) (i : ℕ) :
    |P.derivative.coeff i| ≤ (2 : ℤ)^(τ+n) := by
  rw [coeff_derivative]
  by_cases hi : i+1 ≤ n
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℤ)+1), pow_add]
    exact mul_le_mul (hc _) (by exact_mod_cast hi.trans Nat.lt_two_pow_self.le)
      (by positivity) (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hi)), zero_mul, abs_zero]
    positivity

private theorem term_map (a : List ℤ) (c : Point) (i : ℕ) :
    embed (term (expansion c (asRat a)) i) =
      (taylor (embed c) ((intPoly a).map (algebraMap ℤ ℂ))).coeff i := by
  rw [term_eq, expansion_eq, complex_asRat]

/-- Coordinate size of the computed imaginary part. -/
theorem approxIm_size {a d : List ℤ} (hv : (pair (a,d)).valid)
    (hn : (intPoly d).natDegree ≤ n)
    (ca : ∀ i, |(intPoly a).coeff i| ≤ (2 : ℤ)^τ)
    (cd : ∀ i, |(intPoly d).coeff i| ≤ (2 : ℤ)^τ)
    (hx : Sized m c.1) (hy : Sized m c.2) :
    Sized (12 * evalBits n (τ+n) m + 3) (approxIm a d c) := by
  have ha : (intPoly a).natDegree ≤ n := by
    have hg : intPoly a = 0 ∨ (intPoly a).natDegree + 2 ≤ (intPoly d).natDegree := hv.1
    rcases hg with h | h
    · simp [h]
    · omega
  have hd := (natDegree_derivative_le (intPoly d)).trans ((Nat.sub_le _ _).trans hn)
  have ht := term_map a c 0
  have hu := term_map d c 1
  rw [taylor_coeff_zero] at ht
  rw [taylor_coeff_one, derivative_map] at hu
  obtain ⟨hr,hi⟩ := point_eval_size (τ := τ+n) ha (fun i =>
    (ca i).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _))) hx hy ht
  obtain ⟨hr',hi'⟩ := point_eval_size hd (derivative_coeff_size hn cd) hx hy hu
  have hb := (hr'.mul hr').add (hi'.mul hi')
  rw [approxIm, norm2, sq, sq]
  exact (((hi.mul hr').div hb).sub ((hr.mul hi').div hb)).mono (by omega)

end PlanarHgas.Subdivision
