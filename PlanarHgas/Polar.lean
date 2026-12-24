import PlanarHgas.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.LinearCombination

/-! Polar coordinates on a nonvanishing solution segment. -/

namespace PlanarHgas

open Set Real

noncomputable def radius (x y : ℝ) := Real.sqrt (x ^ 2 + y ^ 2)

noncomputable def radial (P Q : ℝ → ℝ → ℝ) (θ : ℝ) :=
  cos θ * P (cos θ) (sin θ) + sin θ * Q (cos θ) (sin θ)

noncomputable def angular (P Q : ℝ → ℝ → ℝ) (θ : ℝ) :=
  cos θ * Q (cos θ) (sin θ) - sin θ * P (cos θ) (sin θ)

theorem radius_sq (x y : ℝ) : radius x y ^ 2 = x ^ 2 + y ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem continuous_radius : Continuous (fun p : ℝ × ℝ => radius p.1 p.2) :=
  ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt

variable {P Q : ℝ → ℝ → ℝ}

theorem continuous_radial
    (hp : Continuous (fun p : ℝ × ℝ => P p.1 p.2))
    (hq : Continuous (fun p : ℝ × ℝ => Q p.1 p.2)) : Continuous (radial P Q) := by
  have hc := continuous_cos.prodMk continuous_sin
  exact (continuous_cos.mul (hp.comp hc)).add (continuous_sin.mul (hq.comp hc))

theorem continuous_angular
    (hp : Continuous (fun p : ℝ × ℝ => P p.1 p.2))
    (hq : Continuous (fun p : ℝ × ℝ => Q p.1 p.2)) : Continuous (angular P Q) := by
  have hc := continuous_cos.prodMk continuous_sin
  exact (continuous_cos.mul (hq.comp hc)).sub (continuous_sin.mul (hp.comp hc))

theorem contDiff_angular
    (hp : ContDiff ℝ 1 (fun p : ℝ × ℝ => P p.1 p.2))
    (hq : ContDiff ℝ 1 (fun p : ℝ × ℝ => Q p.1 p.2)) : ContDiff ℝ 1 (angular P Q) := by
  have hc := (contDiff_cos (n := 1)).prodMk contDiff_sin
  exact (contDiff_cos.mul (hq.comp hc)).sub (contDiff_sin.mul (hp.comp hc))

theorem periodic_radial (P Q : ℝ → ℝ → ℝ) :
    Function.Periodic (radial P Q) (2 * Real.pi) := by
  intro θ
  simp only [radial, cos_add_two_pi, sin_add_two_pi]

theorem periodic_angular (P Q : ℝ → ℝ → ℝ) :
    Function.Periodic (angular P Q) (2 * Real.pi) := by
  intro θ
  simp only [angular, cos_add_two_pi, sin_add_two_pi]

-- Extend the angular speed constantly beyond each endpoint before integrating.
private theorem angle_primitive {ω : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn ω (Icc 0 T)) (a : ℝ) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = a ∧
      ∀ t ∈ Icc 0 T, HasDerivAt θ (ω t) t := by
  let g := IccExtend hT.le ((Icc 0 T).restrict ω)
  have hg : Continuous g := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_restrict.mp hc)
  let θ (t : ℝ) := a + ∫ u in (0 : ℝ)..t, g u
  have hd (t : ℝ) : HasDerivAt θ (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add a
  refine ⟨θ, continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt),
    by simp [θ], ?_⟩
  intro t ht
  rw [← show g t = ω t from IccExtend_of_mem hT.le _ ht]
  exact hd t

private theorem radius_deriv {x y : ℝ → ℝ} {t p q : ℝ}
    (hx : HasDerivAt x p t) (hy : HasDerivAt y q t) (hr : 0 < radius (x t) (y t)) :
    HasDerivAt (fun s => radius (x s) (y s))
      ((x t * p + y t * q) / radius (x t) (y t)) t := by
  have hp := (Real.sqrt_pos.mp hr).ne'
  convert! ((hx.fun_pow 2).fun_add (hy.fun_pow 2)).sqrt hp using 1
  simp only [radius, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

-- The projection of the unit direction on the moving axis is constant.
private theorem projection_deriv {x y r θ : ℝ → ℝ} {p q t : ℝ}
    (hx : HasDerivAt x p t) (hy : HasDerivAt y q t)
    (hr : 0 < r t) (hs : r t ^ 2 = x t ^ 2 + y t ^ 2)
    (dr : HasDerivAt r ((x t * p + y t * q) / r t) t)
    (dθ : HasDerivAt θ ((x t * q - y t * p) / r t ^ 2) t) :
    HasDerivAt (fun s => (x s * cos (θ s) + y s * sin (θ s)) / r s) 0 t := by
  convert! ((hx.fun_mul dθ.cos).fun_add (hy.fun_mul dθ.sin)).fun_div dr hr.ne' using 1
  symm
  apply div_eq_zero_iff.mpr
  left
  field_simp
  linear_combination (p * cos (θ t) + q * sin (θ t)) * hs

private theorem coords {x y r a : ℝ}
    (hs : r ^ 2 = x ^ 2 + y ^ 2) (hd : x * cos a + y * sin a = r) :
    x = r * cos a ∧ y = r * sin a := by
  have h : (x - r * cos a) ^ 2 + (y - r * sin a) ^ 2 = 0 := by
    linear_combination -hs - 2 * r * hd + r ^ 2 * (cos_sq_add_sin_sq a)
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero] at h
  exact h

private theorem initial_angle (x y : ℝ) :
    ∃ a : ℝ, x * cos a + y * sin a = radius x y := by
  let z : ℂ := ⟨x, y⟩
  refine ⟨z.arg, ?_⟩
  have hx : x = ‖z‖ * cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hy : y = ‖z‖ * sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have hn : ‖z‖ = radius x y := by
    rw [Complex.norm_def, Complex.normSq_mk, radius, sq, sq]
  linear_combination cos z.arg * hx + sin z.arg * hy + ‖z‖ * (cos_sq_add_sin_sq z.arg) + hn

-- Homogeneity separates the common factor r^k from the two rates.
private theorem polar_rates {k : ℕ} {x y r a : ℝ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hr : 0 < r) (hx : x = r * cos a) (hy : y = r * sin a) :
    (x * Q x y - y * P x y) / r ^ 2 = r ^ k * angular P Q a ∧
    (x * P x y + y * Q x y) / r / r = r ^ k * radial P Q a := by
  rw [hx, hy, hP, hQ, pow_succ r k]
  unfold angular radial
  constructor <;> field_simp

/-- Integrating angular speed gives a continuous real angle along the whole
segment, even when the solution crosses the branch cut of the argument. -/
theorem polar_lift_from {k : ℕ} {x y : ℝ → ℝ} {T : ℝ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : Continuous (fun p : ℝ × ℝ => P p.1 p.2))
    (hq : Continuous (fun p : ℝ × ℝ => Q p.1 p.2))
    (hT : 0 < T) (sol : Solves P Q x y T)
    (hn : ∀ t ∈ Icc 0 T, 0 < radius (x t) (y t))
    {a : ℝ} (ha : x 0 * cos a + y 0 * sin a = radius (x 0) (y 0)) :
    ∃ θ : ℝ → ℝ, θ 0 = a ∧ ContinuousOn θ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, x t = radius (x t) (y t) * cos (θ t) ∧
        y t = radius (x t) (y t) * sin (θ t)) ∧
      ∀ t ∈ Ioo 0 T,
        HasDerivAt θ (radius (x t) (y t) ^ k * angular P Q (θ t)) t ∧
        HasDerivAt (fun u => Real.log (radius (x u) (y u)))
          (radius (x t) (y t) ^ k * radial P Q (θ t)) t := by
  obtain ⟨hx, hy, hderiv⟩ := sol
  let r (t : ℝ) := radius (x t) (y t)
  let ω (t : ℝ) := (x t * Q (x t) (y t) - y t * P (x t) (y t)) / r t ^ 2
  have hc : ContinuousOn r (Icc 0 T) :=
    continuous_radius.comp_continuousOn (hx.prodMk hy)
  have hω : ContinuousOn ω (Icc 0 T) := by
    have hp' := hp.comp_continuousOn (hx.prodMk hy)
    have hq' := hq.comp_continuousOn (hx.prodMk hy)
    exact ((hx.mul hq').sub (hy.mul hp')).div (hc.pow 2)
      (fun t ht => (sq_pos_of_pos (hn t ht)).ne')
  obtain ⟨θ, hθ, hθ0, dθ⟩ := angle_primitive hT hω a
  -- The normalised dot product starts at one and has zero derivative.
  let F (t : ℝ) := (x t * cos (θ t) + y t * sin (θ t)) / r t
  have hFc : ContinuousOn F (Icc 0 T) :=
    ((hx.mul (continuous_cos.comp hθ).continuousOn).add
      (hy.mul (continuous_sin.comp hθ).continuousOn)).div hc (fun t ht => (hn t ht).ne')
  have hF0 : F 0 = 1 := by
    unfold F
    rw [hθ0, ha]
    exact div_self (hn 0 (left_mem_Icc.mpr hT.le)).ne'
  have hFd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F 0 t := by
    obtain ⟨dx, dy⟩ := hderiv t ht
    have ht' := Ioo_subset_Icc_self ht
    exact projection_deriv (r := r) dx dy (hn t ht') (radius_sq _ _)
      (radius_deriv dx dy (hn t ht')) (dθ t ht')
  have repr (t : ℝ) (ht : t ∈ Icc 0 T) :
      x t = r t * cos (θ t) ∧ y t = r t * sin (θ t) := by
    have hFt : F t = 1 := by
      rcases ht.1.eq_or_lt with he | ht0
      · exact he ▸ hF0
      obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) ht0
        (hFc.mono (Icc_subset_Icc_right ht.2))
        (fun s hs => hFd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      rw [← hF0, ← sub_eq_zero]
      simpa using (div_eq_iff (sub_ne_zero.mpr ht0.ne')).mp hs.symm
    apply coords (radius_sq _ _)
    simpa only [one_mul] using (div_eq_iff (hn t ht).ne').mp hFt
  refine ⟨θ, hθ0, hθ.continuousOn, repr, ?_⟩
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨hxt, hyt⟩ := repr t ht'
  obtain ⟨hang, hrad⟩ := polar_rates hP hQ (hn t ht') hxt hyt
  obtain ⟨dx, dy⟩ := hderiv t ht
  rw [← hang, ← hrad]
  exact ⟨dθ t ht', (radius_deriv dx dy (hn t ht')).log (hn t ht').ne'⟩

/-- Integrating angular speed gives a continuous real angle along the whole
segment, even when the solution crosses the branch cut of the argument. -/
theorem polar_lift {k : ℕ} {x y : ℝ → ℝ} {T : ℝ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : Continuous (fun p : ℝ × ℝ => P p.1 p.2))
    (hq : Continuous (fun p : ℝ × ℝ => Q p.1 p.2))
    (hT : 0 < T) (sol : Solves P Q x y T)
    (hn : ∀ t ∈ Icc 0 T, 0 < radius (x t) (y t)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, x t = radius (x t) (y t) * cos (θ t) ∧
        y t = radius (x t) (y t) * sin (θ t)) ∧
      ∀ t ∈ Ioo 0 T,
        HasDerivAt θ (radius (x t) (y t) ^ k * angular P Q (θ t)) t ∧
        HasDerivAt (fun u => Real.log (radius (x u) (y u)))
          (radius (x t) (y t) ^ k * radial P Q (θ t)) t := by
  obtain ⟨a, ha⟩ := initial_angle (x 0) (y 0)
  obtain ⟨θ, _, hθ, hc, hd⟩ := polar_lift_from hP hQ hp hq hT sol hn ha
  exact ⟨θ, hθ, hc, hd⟩

end PlanarHgas
