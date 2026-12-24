import PlanarHgas.Centre
import PlanarHgas.FixedDegree

/-! The odd-degree majority construction for centres in Corollary 9.5. -/

namespace PlanarHgas
open Real

/-- For the trace-zero linear family multiplied by the positive homogeneous
factor of degree 2d, a centre is equivalent to a positive determinant. -/
theorem centre_family_iff (d : ℕ) (u v : ℝ) :
    Centre (field (fun x y => gasFactor d x y * (u * x - v * y))
      (fun x y => gasFactor d x y * (x - u * y))) ↔ 0 < v - u ^ 2 := by
  let U : Component := fun x y => u * x - v * y
  let W : Component := fun x y => x - u * y
  let P : Component := fun x y => gasFactor d x y * U x y
  let Q : Component := fun x y => gasFactor d x y * W x y
  have hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2) := by
    apply (gasFactor_smooth d).mul
    unfold U
    fun_prop
  have hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2) := by
    apply (gasFactor_smooth d).mul
    unfold W
    fun_prop
  have hP (r x y : ℝ) : P (r * x) (r * y) = r ^ (2 * d + 1) * P x y := by
    unfold P U
    rw [gasFactor_homogeneous, pow_succ]
    ring
  have hQ (r x y : ℝ) : Q (r * x) (r * y) = r ^ (2 * d + 1) * Q x y := by
    unfold Q W
    rw [gasFactor_homogeneous, pow_succ]
    ring
  let E (t : ℝ) := (cos t - u * sin t) ^ 2 + (v - u ^ 2) * sin t ^ 2
  have hΩ (t : ℝ) : angular P Q t = gasFactor d (cos t) (sin t) * E t := by
    unfold angular P Q U W E
    ring
  refine (centre_iff hP hQ hp hq).trans ?_
  constructor
  · rintro ⟨hne, _⟩
    by_contra! hdet
    -- The quadratic form is nonpositive at an angle with cos t = u sin t.
    have hh : Continuous (fun t : ℝ => cos t - u * sin t) := by fun_prop
    obtain ⟨t, ht⟩ := intermediate_value_univ π 0 hh
      (show (0 : ℝ) ∈ Set.Icc (cos π - u * sin π) (cos 0 - u * sin 0) by simp)
    change cos t - u * sin t = 0 at ht
    have ht' : E t ≤ 0 := by
      unfold E
      rw [ht, zero_pow (by decide : 2 ≠ 0), zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg hdet (sq_nonneg _)
    have hc : Continuous E := by unfold E; fun_prop
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc ⟨ht', by simp [E]⟩
    exact hne s (by rw [hΩ, hs, mul_zero])
  · intro hdet
    have hE (t : ℝ) : 0 < E t := by
      unfold E
      by_cases h : sin t = 0
      · simpa [h] using (show (0 : ℝ) < cos t ^ 2 + sin t ^ 2 by
          rw [cos_sq_add_sin_sq]; exact one_pos)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h))
    have hpos (t : ℝ) : 0 < angular P Q t := by
      rw [hΩ]
      exact mul_pos (gasFactor_pos d t) (hE t)
    refine ⟨fun t => (hpos t).ne', ?_⟩
    -- The angular integrand is the derivative of a periodic logarithm.
    have dE (t : ℝ) : HasDerivAt E (-2 * radial U W t) t := by
      have dc := hasDerivAt_cos t
      have ds := hasDerivAt_sin t
      convert! ((dc.fun_sub (ds.const_mul u)).fun_pow 2).fun_add
        ((ds.fun_pow 2).const_mul (v - u ^ 2)) using 1
      simp only [radial, U, W, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    let F (t : ℝ) := (-1 / 2) * log (E t)
    have dF (t : ℝ) : HasDerivAt F (radial P Q t / |angular P Q t|) t := by
      have hR : radial P Q t = gasFactor d (cos t) (sin t) * radial U W t := by
        unfold radial P Q
        ring
      rw [abs_of_pos (hpos t), hR, hΩ, mul_div_mul_left _ _ (gasFactor_pos d t).ne']
      convert! ((dE t).log (hE t).ne').const_mul (-1 / 2) using 1
      ring
    have hc := (continuous_radial hp.continuous hq.continuous).div
      (continuous_angular hp.continuous hq.continuous).abs (fun t => (abs_pos.mpr (hpos t).ne').ne')
    unfold turnIntegral
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t)
      (hc.intervalIntegrable _ _)]
    simp [F, E]

/-- The origin is a centre in degree 2d+1 exactly when fewer than half
the input bits are one. A tie gives no centre. -/
theorem majority_centre (d : ℕ) {n : ℕ} {w : ℕ → ℕ}
    (hn : 0 < n) (hw : ∀ i ∈ Finset.Icc 1 n, w i ≤ 1) :
    let k := spacing n
    let m := 2 * k * sigma n n + 2
    let a := Counting.a n k w
    let b := Counting.b n k ((n + 1) / 2) w
    let e := Counting.e n k
    let u : ℝ := shiftedU m a e
    let v : ℝ := shiftedV m a b e
    Centre (field (fun x y => gasFactor d x y * (u * x - v * y))
      (fun x y => gasFactor d x y * (x - u * y))) ↔ 2 * (∑ i ∈ Finset.Icc 1 n, w i) < n := by
  intro k m a b e u v
  have hk : 0 < k := by unfold k spacing; omega
  obtain ⟨_, _, hpos⟩ := Counting.determinant m (t := (n + 1) / 2) hn hk (by omega) hw
  unfold shiftedDet at hpos
  have hdet : 0 < v - u ^ 2 ↔ (∑ i ∈ Finset.Icc 1 n, w i) < (n + 1) / 2 := by
    unfold u v
    exact_mod_cast hpos
  exact (centre_family_iff d u v).trans (hdet.trans (by omega))

end PlanarHgas
