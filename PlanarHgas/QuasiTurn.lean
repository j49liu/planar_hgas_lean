import PlanarHgas.QuasiIntegral
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A global parametrization of the weighted circle with the prescribed
tangent field and an explicit first return. -/

namespace PlanarHgas.Quasi
open Set Real

-- A positive periodic derivative makes the time change a global order
-- isomorphism. Its inverse is differentiable everywhere.
private theorem change_time {w : ℝ → ℝ} (hc : Continuous w) (hw : ∀ t, 0 < w t)
    (hper : Function.Periodic w (2 * π)) :
    ∃ f : ℝ ≃o ℝ, f 0 = 0 ∧ (∀ t, f (t + 2 * π) = f t + f (2 * π)) ∧
      ∀ t, HasDerivAt f.symm (w (f.symm t))⁻¹ t := by
  let F (s : ℝ) := ∫ t in (0 : ℝ)..s, w t
  have hF (t : ℝ) : HasDerivAt F (w t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have h0 : F 0 = 0 := intervalIntegral.integral_same
  have hm : StrictMono F := strictMono_of_hasDerivAt_pos hF hw
  have ht : 0 < F (2 * π) := h0.symm.trans_lt (hm (by positivity))
  have hmul (m : ℤ) : F (m * (2 * π)) = m * F (2 * π) := by
    simpa only [F, zero_add, zsmul_eq_mul] using
      hper.intervalIntegral_add_zsmul_eq m 0 (fun a b => hc.intervalIntegrable a b)
  have honto : Function.Surjective F := by
    intro t
    obtain ⟨n, hn⟩ := exists_int_gt (|t| / F (2 * π))
    obtain ⟨hl, hu⟩ := abs_lt.mp ((div_lt_iff₀ ht).mp hn)
    exact intermediate_value_univ ((-n : ℤ) * (2 * π)) ((n : ℝ) * (2 * π)) hf
      (show t ∈ Icc (F ((-n : ℤ) * (2 * π))) (F ((n : ℝ) * (2 * π))) by
        rw [hmul, hmul, Int.cast_neg, neg_mul]
        exact ⟨hl.le, hu.le⟩)
  let f := hm.orderIsoOfSurjective _ honto
  refine ⟨f, h0, fun t => ?_, fun t => ?_⟩
  · simpa only [zero_add] using
      hper.intervalIntegral_add_eq_add 0 t (fun a b => hc.intervalIntegrable a b)
  · exact (hF (f.symm t)).of_local_left_inverse f.symm.continuous.continuousAt
      (hw _).ne' (Filter.Eventually.of_forall fun y => f.apply_symm_apply y)

variable {p q : ℕ}

-- Differentiate the level equation, then solve for both components using
-- the angular numerator p x y' − q y x'.
private theorem tangent {x y : ℝ → ℝ} {a b w t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : ∀ s, OnS p q (x s) (y s)) (dx : HasDerivAt x a t) (dy : HasDerivAt y b t)
    (hk : p * x t * b - q * y t * a = 2 * p * q * w) :
    a = -2 * p * y t ^ (2 * p - 1) * w ∧ b = 2 * q * x t ^ (2 * q - 1) * w := by
  have hconst : (fun s => x s ^ (2 * q) + y s ^ (2 * p)) = fun _ => (1 : ℝ) := funext hs
  have hder := (dx.fun_pow (2 * q)).fun_add (dy.fun_pow (2 * p))
  rw [hconst] at hder
  have he := hder.unique (hasDerivAt_const t (1 : ℝ))
  push_cast at he
  have hu : x t ^ (2 * q - 1) * x t + y t ^ (2 * p - 1) * y t = 1 := by
    rw [pow_sub_one_mul (by omega : 2 * q ≠ 0), pow_sub_one_mul (by omega : 2 * p ≠ 0)]
    exact hs t
  constructor
  · apply mul_left_cancel₀ (by positivity : (q : ℝ) ≠ 0)
    linear_combination (x t / 2) * he - y t ^ (2 * p - 1) * hk - (q * a) * hu
  · apply mul_left_cancel₀ (by positivity : (p : ℝ) ≠ 0)
    linear_combination (y t / 2) * he + x t ^ (2 * q - 1) * hk - (p * b) * hu

private theorem parametrized_deriv (hp : 0 < p) (hq : 0 < q)
    {r : ℝ → ℝ} (hr : Differentiable ℝ r)
    (hs : ∀ s, OnS p q (r s ^ p * cos s) (r s ^ q * sin s)) (t : ℝ) :
    let x (s : ℝ) := r s ^ p * cos s
    let y (s : ℝ) := r s ^ q * sin s
    let w := r t ^ p * r t ^ q * (p * cos t ^ 2 + q * sin t ^ 2) / (2 * p * q)
    HasDerivAt x (-2 * p * y t ^ (2 * p - 1) * w) t ∧
    HasDerivAt y (2 * q * x t ^ (2 * q - 1) * w) t := by
  intro x y w
  have dr := (hr t).hasDerivAt
  have dx := (dr.fun_pow p).fun_mul (hasDerivAt_cos t)
  have dy := (dr.fun_pow q).fun_mul (hasDerivAt_sin t)
  have htan := tangent (x := x) (y := y) (w := w) hp hq hs dx dy
  have hk := htan (by
    unfold w x y
    rw [mul_div_cancel₀ _ (by positivity : (2 * p * q : ℝ) ≠ 0),
      ← pow_sub_one_mul hp.ne' (r t), ← pow_sub_one_mul hq.ne' (r t)]
    ring)
  rw [← hk.1, ← hk.2]
  exact ⟨dx, dy⟩

-- Rescale the Euclidean circle along (x,y) ↦ (r^p x,r^q y).
private theorem radial_profile (hp : 0 < p) (hq : 0 < q) :
    ∃ r : ℝ → ℝ, Differentiable ℝ r ∧ (∀ t, 0 < r t) ∧ r 0 = 1 ∧
      Function.Periodic r (2 * π) ∧
      ∀ s, OnS p q (r s ^ p * cos s) (r s ^ q * sin s) := by
  let H (t : ℝ) := cos t ^ (2 * q) + sin t ^ (2 * p)
  let n := 2 * p * q
  have hn : 0 < n := by unfold n; positivity
  have hH (t : ℝ) : 0 < H t := by
    unfold H
    rw [pow_mul, pow_mul]
    by_cases hc : cos t = 0
    · have hsin : 0 < sin t ^ 2 := by
        have ht := cos_sq_add_sin_sq t
        rw [hc] at ht
        linarith
      exact add_pos_of_nonneg_of_pos (pow_nonneg (sq_nonneg _) _) (pow_pos hsin _)
    · exact add_pos_of_pos_of_nonneg (pow_pos (sq_pos_of_ne_zero hc) _) (pow_nonneg (sq_nonneg _) _)
  let r (t : ℝ) := H t ^ (-1 / (n : ℝ))
  have dH : Differentiable ℝ H := by unfold H; fun_prop
  refine ⟨r, dH.rpow_const (fun t => Or.inl (hH t).ne'),
    fun t => Real.rpow_pos_of_pos (hH t) _, ?_, ?_, ?_⟩
  · simp [r, H, zero_pow (by omega : 2 * p ≠ 0)]
  · intro t; simp [r, H]
  · intro t
    have hpow : r t ^ n = (H t)⁻¹ := by
      unfold r
      rw [← Real.rpow_mul_natCast (hH t).le, div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
        Real.rpow_neg_one]
    rw [OnS, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
       show p * (2 * q) = n by unfold n; ring, show q * (2 * p) = n by unfold n; ring,
       ← mul_add, hpow]
    exact inv_mul_cancel₀ (hH t).ne'

-- Rescale a point on S back to the unit circle. The positive radial
-- profile must undo this rescaling, since the level scales by s^(2pq).
private theorem profile_covers (hp : 0 < p) (hq : 0 < q)
    {r : ℝ → ℝ} (hr : ∀ t, 0 < r t)
    (hs : ∀ t, OnS p q (r t ^ p * cos t) (r t ^ q * sin t))
    {x y : ℝ} (hxy : OnS p q x y) :
    ∃ t, r t ^ p * cos t = x ∧ r t ^ q * sin t = y := by
  have hge : 1 ≤ x ^ 2 + y ^ 2 := by
    by_contra! h
    have hx := pow_le_of_le_one (sq_nonneg x) (by linarith [sq_nonneg y]) hq.ne'
    have hy := pow_le_of_le_one (sq_nonneg y) (by linarith [sq_nonneg x]) hp.ne'
    rw [OnS, pow_mul, pow_mul] at hxy
    linarith
  let F (a : ℝ) := (a ^ p * x) ^ 2 + (a ^ q * y) ^ 2
  have hc : Continuous F := by unfold F; fun_prop
  have hmem : 1 ∈ Icc (F 0) (F 1) := by
    simp [F, zero_pow hp.ne', zero_pow hq.ne', hge]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hmem
  let z : ℂ := ⟨a ^ p * x, a ^ q * y⟩
  have hn : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by decide : 2 ≠ 0)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa only [F, z, sq] using he
  have hx : cos z.arg = a ^ p * x := by
    simpa only [hn, one_mul] using Complex.norm_mul_cos_arg z
  have hy : sin z.arg = a ^ q * y := by
    simpa only [hn, one_mul] using Complex.norm_mul_sin_arg z
  have h := hs z.arg
  rw [hx, hy, ← mul_assoc, ← mul_assoc (r z.arg ^ q), ← mul_pow, ← mul_pow] at h
  have hprod : r z.arg * a = 1 := by
    apply (pow_eq_one_iff_of_nonneg (mul_nonneg (hr z.arg).le ha.1)
      (by positivity : p * (2*q) ≠ 0)).mp
    rw [OnS, mul_pow _ x, mul_pow _ y, ← pow_mul, ← pow_mul,
      show q * (2*p) = p * (2*q) by ring, ← mul_add, show x^(2*q) + y^(2*p) = 1 from hxy,
      mul_one] at h
    exact h
  exact ⟨z.arg, by rw [hx, ← mul_assoc, ← mul_pow, hprod, one_pow, one_mul],
    by rw [hy, ← mul_assoc, ← mul_pow, hprod, one_pow, one_mul]⟩

/-- The auxiliary tangent field admits a global periodic solution starting
at (1,0) that covers S with period equal to its first positive return time. -/
theorem exists_covering_turn (hp : 0 < p) (hq : 0 < q) :
    ∃ (u v : ℝ → ℝ) (T : ℝ), Turn p q u v T ∧ Function.Periodic u T ∧
      Function.Periodic v T ∧ (∀ x y, OnS p q x y → ∃ t, u t = x ∧ v t = y) := by
  obtain ⟨r, dr, hr, hr0, hper, hs⟩ := radial_profile hp hq
  let x (t : ℝ) := r t ^ p * cos t
  let y (t : ℝ) := r t ^ q * sin t
  let w (t : ℝ) := r t ^ p * r t ^ q * (p * cos t ^ 2 + q * sin t ^ 2) / (2 * p * q : ℝ)
  have hw (t : ℝ) : 0 < w t := by
    have h : 0 < (p:ℝ) * cos t ^ 2 + q * sin t ^ 2 := by
      have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
      have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
      linarith only [le_mul_of_one_le_left (sq_nonneg (cos t)) hp',
        le_mul_of_one_le_left (sq_nonneg (sin t)) hq', cos_sq_add_sin_sq t]
    exact div_pos (mul_pos (mul_pos (pow_pos (hr t) _) (pow_pos (hr t) _)) h) (by positivity)
  have hc : Continuous w := by have hc := dr.continuous; unfold w; fun_prop
  have hwper : Function.Periodic w (2 * π) := by intro t; simp [w, hper t]
  obtain ⟨f, hf0, hfp, df⟩ := change_time hc hw hwper
  have ht : 0 < f (2 * π) := hf0.symm.trans_lt (f.strictMono (by positivity))
  have g0 : f.symm 0 = 0 := by rw [← f.injective.eq_iff, f.apply_symm_apply, hf0]
  have gper (t : ℝ) : f.symm (t + f (2 * π)) = f.symm t + 2 * π := by
    apply f.injective
    rw [f.apply_symm_apply, hfp, f.apply_symm_apply]
  let u := x ∘ f.symm
  let v := y ∘ f.symm
  have pu : Function.Periodic u (f (2 * π)) := by
    intro t; simp only [u, Function.comp_apply, gper, x, hper (f.symm t), cos_add_two_pi]
  have pv : Function.Periodic v (f (2 * π)) := by
    intro t; simp only [v, Function.comp_apply, gper, y, hper (f.symm t), sin_add_two_pi]
  have hu : u 0 = 1 := by simp [u, x, g0, hr0]
  have hv : v 0 = 0 := by simp [v, y, g0]
  refine ⟨u, v, f (2 * π), ⟨ht, ⟨hu,hv⟩, ?_, ?_, ?_, ?_⟩, pu, pv, ?_⟩
  · exact ⟨by simpa using (pu 0).trans hu, by simpa using (pv 0).trans hv⟩
  · intro t h he
    have hlo : 0 < f.symm t := g0.symm.trans_lt (f.symm.strictMono h.1)
    have hhi : f.symm t < 2 * π := (f.symm.strictMono h.2).trans_eq (f.symm_apply_apply _)
    change r (f.symm t) ^ p * cos (f.symm t) = 1 ∧ r (f.symm t) ^ q * sin (f.symm t) = 0 at he
    have hsin : sin (f.symm t) = 0 := (mul_eq_zero.mp he.2).resolve_left (pow_pos (hr _) q).ne'
    have hcos : 0 < cos (f.symm t) :=
      (mul_pos_iff_of_pos_left (pow_pos (hr _) p)).mp (he.1.symm ▸ one_pos)
    have h1 : cos (f.symm t) = 1 := by nlinarith [cos_sq_add_sin_sq (f.symm t)]
    exact hlo.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hhi).mp h1)
  · intro t
    have dx : HasDerivAt x (-2 * p * y (f.symm t) ^ (2*p-1) * w (f.symm t)) (f.symm t) :=
      (parametrized_deriv hp hq dr hs (f.symm t)).1
    have dx' := dx.comp t (df t)
    rw [mul_assoc, mul_inv_cancel₀ (hw _).ne', mul_one] at dx'
    exact dx'
  · intro t
    have dy : HasDerivAt y (2 * q * x (f.symm t) ^ (2*q-1) * w (f.symm t)) (f.symm t) :=
      (parametrized_deriv hp hq dr hs (f.symm t)).2
    have dy' := dy.comp t (df t)
    rw [mul_assoc, mul_inv_cancel₀ (hw _).ne', mul_one] at dy'
    exact dy'
  · intro a b hab
    obtain ⟨s, hx, hy⟩ := profile_covers hp hq hr hs hab
    refine ⟨f s, ?_⟩
    simp only [u, v, Function.comp_apply, f.symm_apply_apply]
    exact ⟨hx,hy⟩

theorem exists_periodic_turn (hp : 0 < p) (hq : 0 < q) :
    ∃ (u v : ℝ → ℝ) (T : ℝ), Turn p q u v T ∧ Function.Periodic u T ∧ Function.Periodic v T := by
  obtain ⟨u, v, T, h, hu, hv, _⟩ := exists_covering_turn hp hq
  exact ⟨u, v, T, h, hu, hv⟩

theorem exists_turn (hp : 0 < p) (hq : 0 < q) : ∃ u v T, Turn p q u v T := by
  obtain ⟨u, v, T, h, _⟩ := exists_periodic_turn hp hq
  exact ⟨u, v, T, h⟩

theorem Turn.least_period {u v : ℝ → ℝ} {T : ℝ} (h : Turn p q u v T)
    (hu : Function.Periodic u T) (hv : Function.Periodic v T) :
    IsLeast {t : ℝ | 0 < t ∧ Function.Periodic u t ∧ Function.Periodic v t} T := by
  refine ⟨⟨h.pos, hu, hv⟩, ?_⟩
  rintro t ⟨ht, pu, pv⟩
  exact le_of_not_gt fun hl => h.first t ⟨ht, hl⟩
    ⟨by simpa using (pu 0).trans h.start.1, by simpa using (pv 0).trans h.start.2⟩

/-- The parity formulas apply over an actual least period of the
auxiliary field for every rotating input. -/
theorem exists_rotating_turn {δ : ℕ} {P Q : Component}
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (hr : Rotating p q P Q) :
    ∃ (u v : ℝ → ℝ) (T : ℝ), Turn p q u v T ∧
      IsLeast {t : ℝ | 0 < t ∧ Function.Periodic u t ∧ Function.Periodic v t} T ∧
      ((Even p ∨ Even q) → turn p q P Q u v T = 0) ∧
      ∃ (d : ℕ) (L : Reduction p q d P Q), Odd d ∧
        (Odd p → Odd q → turn p q P Q u v T =
          (∫ t in (0 : ℝ)..2 * π, L.integrand t) / (p * q : ℝ)) := by
  obtain ⟨u, v, T, h, hu, hv⟩ := exists_periodic_turn hp hq
  obtain ⟨_, _, _, hd, L, _⟩ := rotating_form hp hq hc hP hQ hr
  exact ⟨u, v, T, h, h.least_period hu hv, fun he => L.even_integral hp hq he hr h,
    _, L, hd, fun hop hoq => L.odd_integral hop hoq hr h⟩

end PlanarHgas.Quasi
