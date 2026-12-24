import PlanarHgas.Criterion
import PlanarHgas.Counting

/-! The odd-degree family in the fixed-degree GAS lower bound of Section 5. -/

namespace PlanarHgas

open Real Set

/-- The positive factor that raises the linear field to degree 2k+1. -/
noncomputable def gasFactor (k : ℕ) (x y : ℝ) : ℝ :=
  if k = 0 then 1 else x ^ (2 * k) + y ^ (2 * k)

theorem gasFactor_pos (k : ℕ) (θ : ℝ) : 0 < gasFactor k (cos θ) (sin θ) := by
  unfold gasFactor
  split
  · exact one_pos
  · rw [pow_mul, pow_mul]
    rcases lt_or_eq_of_le (sq_nonneg (cos θ)) with h | h
    · exact add_pos_of_pos_of_nonneg (pow_pos h _) (pow_nonneg (sq_nonneg _) _)
    · have hs : 0 < sin θ ^ 2 := by linarith [cos_sq_add_sin_sq θ]
      exact add_pos_of_nonneg_of_pos (pow_nonneg (sq_nonneg _) _) (pow_pos hs _)

theorem gasFactor_homogeneous (k : ℕ) (r x y : ℝ) :
    gasFactor k (r * x) (r * y) = r ^ (2 * k) * gasFactor k x y := by
  by_cases h : k = 0
  · simp [h, gasFactor]
  · simp only [gasFactor, if_neg h, mul_pow, mul_add]

theorem gasFactor_smooth (k : ℕ) :
    ContDiff ℝ 1 (fun z : Plane => gasFactor k z.1 z.2) := by
  by_cases h : k = 0
  · simp only [gasFactor, if_pos h]
    exact contDiff_const
  · simp only [gasFactor, if_neg h]
    exact (contDiff_fst.pow _).add (contDiff_snd.pow _)

-- At an invariant ray the unscaled radial rate c is an eigenvalue.
private theorem ray_equation {a b e x y : ℝ} (hu : x ^ 2 + y ^ 2 = 1)
    (hz : x * (x - e * y) - y * (-a * x + b * y) = 0) :
    let c := x * (-a * x + b * y) + y * (x - e * y)
    (c + a) * (c + e) = b ∧ (c + e) * y = x := by
  let c := x * (-a * x + b * y) + y * (x - e * y)
  have hx : (c + a) * x = b * y := by
    unfold c
    linear_combination (-a * x + b * y) * hu + y * hz
  have hy : (c + e) * y = x := by
    unfold c
    linear_combination (x - e * y) * hu - x * hz
  have hne : y ≠ 0 := by
    intro h
    rw [h, mul_zero] at hy
    simp [h, ← hy] at hu
  exact ⟨mul_right_cancel₀ hne (by rw [mul_assoc, hy, hx]), hy⟩

/-- For the family of Theorem 5.4 the determinant of the original matrix
decides global asymptotic stability at every odd degree. -/
theorem gas_family_iff (k : ℕ) {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (he : 0 < e) :
    GAS (field (fun x y => gasFactor k x y * (-a * x + b * y))
      (fun x y => gasFactor k x y * (x - e * y))) ↔ b < a * e := by
  let U : Component := fun x y => -a * x + b * y
  let W : Component := fun x y => x - e * y
  let P : Component := fun x y => gasFactor k x y * U x y
  let Q : Component := fun x y => gasFactor k x y * W x y
  have hu : ContDiff ℝ 1 (fun z : Plane => U z.1 z.2) := by unfold U; fun_prop
  have hw : ContDiff ℝ 1 (fun z : Plane => W z.1 z.2) := by unfold W; fun_prop
  have hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2) := (gasFactor_smooth k).mul hu
  have hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2) := (gasFactor_smooth k).mul hw
  have hP (r x y : ℝ) : P (r*x) (r*y) = r ^ (2*k+1) * P x y := by
    unfold P U
    rw [gasFactor_homogeneous, pow_succ]
    ring
  have hQ (r x y : ℝ) : Q (r*x) (r*y) = r ^ (2*k+1) * Q x y := by
    unfold Q W
    rw [gasFactor_homogeneous, pow_succ]
    ring
  -- The common factor preserves angular zeros and the sign of the radial rate.
  have hz (θ : ℝ) : angular P Q θ = 0 ↔ angular U W θ = 0 := by
    have h : angular P Q θ = gasFactor k (cos θ) (sin θ) * angular U W θ := by
      unfold angular P Q
      ring
    rw [h, mul_eq_zero, or_iff_right (gasFactor_pos k θ).ne']
  have hr (θ : ℝ) : radial P Q θ < 0 ↔ radial U W θ < 0 := by
    have h : radial P Q θ = gasFactor k (cos θ) (sin θ) * radial U W θ := by
      unfold radial P Q
      ring
    simpa only [h, mul_zero] using
      (mul_lt_mul_iff_right₀ (gasFactor_pos k θ) (b := radial U W θ) (c := 0))
  -- The angular form goes from 1 to -b in the first quadrant.
  have hK := continuous_angular hu.continuous hw.continuous
  have hsign : (0 : ℝ) ∈ Ioo (angular U W (π / 2)) (angular U W 0) := by
    simp [angular, U, W, hb]
  obtain ⟨θ, hθ, hzero⟩ := intermediate_value_Ioo' pi_div_two_pos.le
    hK.continuousOn hsign
  have hchar (t : ℝ) (ht : angular U W t = 0) :
      (radial U W t + a) * (radial U W t + e) = b ∧
      (radial U W t + e) * sin t = cos t :=
    ray_equation (a := a) (b := b) (e := e) (cos_sq_add_sin_sq t) ht
  constructor
  · intro gas
    have hneg := (hr θ).mp (gas_radial_neg hP hQ hp hq gas θ ((hz θ).mpr hzero))
    obtain ⟨heq, hy⟩ := hchar θ hzero
    have hsin := sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (half_lt_self pi_pos))
    have hcos := cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos pi_div_two_pos).trans hθ.1, hθ.2⟩
    have hpos : 0 < radial U W θ + e := (mul_pos_iff_of_pos_right hsin).mp (hy.symm ▸ hcos)
    calc
      b = (radial U W θ + a) * (radial U W θ + e) := heq.symm
      _ < a * (radial U W θ + e) := mul_lt_mul_of_pos_right (by linarith) hpos
      _ ≤ a * e := mul_le_mul_of_nonneg_left (by linarith) ha
  · intro det
    apply gas_of_polar_test hP hQ hp hq
    refine Or.inl ⟨⟨θ, (hz θ).mpr hzero⟩, ?_⟩
    intro t ht
    apply (hr t).mpr
    by_contra! hnonneg
    have heq := (hchar t ((hz t).mp ht)).1
    have hle : a * e ≤ b := by
      rw [← heq]
      exact mul_le_mul (le_add_of_nonneg_left hnonneg) (le_add_of_nonneg_left hnonneg)
        he.le (add_nonneg hnonneg ha)
    exact (not_le.mpr det) hle

/-- The field of degree 2d+1 constructed from the input bits is GAS exactly
when the number of ones reaches t. For majority take t = ⌈n/2⌉. -/
theorem threshold_gas (d : ℕ) {n k t : ℕ} {w : ℕ → ℕ}
    (hn : 0 < n) (hk : 0 < k) (ht : 0 < t) (hw : ∀ i ∈ Finset.Icc 1 n, w i ≤ 1) :
    let a : ℝ := Counting.a n k w
    let b : ℝ := Counting.b n k t w
    let e : ℝ := Counting.e n k
    GAS (field (fun x y => gasFactor d x y * (-a * x + b * y))
      (fun x y => gasFactor d x y * (x - e * y))) ↔ t ≤ ∑ i ∈ Finset.Icc 1 n, w i := by
  have hb : 0 < Counting.b n k t w := by
    have := Counting.b_odd hn hk t w
    omega
  have he : 0 < (Counting.e n k : ℝ) := by exact_mod_cast Counting.e_pos hn k
  dsimp only
  rw [gas_family_iff d (Nat.cast_nonneg _) (Nat.cast_pos.mpr hb) he]
  exact_mod_cast Counting.threshold hk ht hw

end PlanarHgas
