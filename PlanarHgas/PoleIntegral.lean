import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Symmetric real-line integrals of the individual terms in a complex
partial fraction expansion. A simple pole requires the symmetric limit. -/

namespace PlanarHgas

open Complex Filter Topology

-- Rotate the translated real axis into the domain of the principal logarithm.
-- After dividing both endpoints by R, their limits are u and -u.
private theorem simple_pole_limit {z u : ℂ} (hu : u ∈ slitPlane) (hu' : -u ∈ slitPlane)
    (hrot : ∀ t : ℝ, u * ((t : ℂ) - z) ∈ slitPlane) :
    Tendsto (fun R : ℝ => ∫ t in -R..R, (1 : ℂ) / ((t : ℂ) - z))
      atTop (𝓝 (log u - log (-u))) := by
  have hn (t : ℝ) := slitPlane_ne_zero (hrot t)
  have hc : Continuous (fun t : ℝ => (1 : ℂ) / ((t : ℂ) - z)) :=
    continuous_const.div (continuous_ofReal.sub continuous_const)
      (fun t => right_ne_zero_of_mul (hn t))
  let F (t : ℝ) := log (u * ((t : ℂ) - z))
  have hd (t : ℝ) : HasDerivAt F (1 / ((t : ℂ) - z)) t := by
    have h := (((hasDerivAt_id' (t : ℂ)).sub_const z).const_mul u).clog (hrot t)
    rw [mul_div_mul_left _ _ (slitPlane_ne_zero hu)] at h
    exact h.comp_ofReal
  let f (R : ℝ) := u * z / (R : ℂ)
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f, div_eq_mul_inv] using tendsto_inv_atTop_zero.ofReal.const_mul (u * z)
  have hlim (v : ℂ) : Tendsto (fun R => v - f R) atTop (𝓝 v) := by
    simpa only [sub_zero] using hf.const_sub v
  apply (((hlim u).clog hu).sub ((hlim (-u)).clog hu')).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have scale (t : ℝ) (v : ℂ) (hv : u * t = (R : ℂ) * v) :
      F t = Real.log R + log (v - f R) := by
    have he : u * ((t : ℂ) - z) = (R : ℂ) * (v - f R) := by
      rw [mul_sub, hv, mul_sub, show f R = u * z / R from rfl,
        mul_div_cancel₀ _ (ofReal_ne_zero.mpr hR.ne')]
    have hne := hn t
    rw [he] at hne
    unfold F
    rw [he, log_ofReal_mul hR (right_ne_zero_of_mul hne)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _), scale R u (mul_comm _ _),
    scale (-R) (-u) (by rw [ofReal_neg, mul_neg, mul_neg, mul_comm u]),
    add_sub_add_left_eq_sub]

-- For a pole of order n+1 with n positive, a primitive is -(t-z)⁻ⁿ/n.
-- It tends to zero at both ends of the real axis.
private theorem higher_pole_limit {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun R : ℝ => ∫ t in -R..R, (1 : ℂ) / ((t : ℂ) - z) ^ (n + 1))
      atTop (𝓝 0) := by
  have hne (t : ℝ) : (t : ℂ) - z ≠ 0 := by
    intro h
    exact hz (by rw [← sub_eq_zero.mp h, ofReal_im])
  have hc : Continuous (fun t : ℝ => (1 : ℂ) / ((t : ℂ) - z) ^ (n + 1)) :=
    continuous_const.div ((continuous_ofReal.sub continuous_const).pow _)
      (fun t => pow_ne_zero _ (hne t))
  let F (t : ℝ) := (((t : ℂ) - z)⁻¹) ^ n / -(n : ℂ)
  have hd (t : ℝ) : HasDerivAt F (1 / ((t : ℂ) - z) ^ (n + 1)) t := by
    have hx := hne t
    have hm : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hi := ((hasDerivAt_id' (t : ℂ)).sub_const z).fun_inv hx
    convert! ((hi.fun_pow n).div_const (-(n : ℂ))).comp_ofReal using 1
    rw [inv_pow, show n + 1 = n - 1 + 2 by omega, pow_add]
    field_simp
  have hlim {l : Filter ℝ} (h : Tendsto ofReal l (Bornology.cobounded ℂ)) :
      Tendsto F l (𝓝 0) := by
    have hi := tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded z).comp h)
    simpa only [Function.comp_def, zero_pow hn, zero_div] using
      (hi.pow n).div_const (-(n : ℂ))
  have hp := hlim (l := atTop) (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
  have hm := hlim (l := atBot) (RCLike.tendsto_ofReal_atBot_cobounded ℂ)
  simp_rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simpa only [Function.comp_def, sub_zero] using hp.sub (hm.comp tendsto_neg_atTop_atBot)

/-- A simple nonreal pole contributes πi times the sign of its imaginary part
in the symmetric limit. Higher powers contribute zero. -/
theorem pole_limit {z : ℂ} (hz : z.im ≠ 0) (m : ℕ) :
    Tendsto (fun R : ℝ => ∫ t in -R..R, (1 : ℂ) / ((t : ℂ) - z) ^ (m + 1)) atTop
      (𝓝 (if m = 0 then (if 0 < z.im then 1 else -1 : ℂ) * Real.pi * Complex.I else 0)) := by
  by_cases hm : m = 0
  · simp only [hm, zero_add, pow_one, if_true]
    have hi : I ∈ slitPlane := by simp [mem_slitPlane_iff]
    have hni : -I ∈ slitPlane := by simp [mem_slitPlane_iff]
    rcases hz.lt_or_gt with hneg | hpos
    · have hrot (t : ℝ) : -I * ((t : ℂ) - z) ∈ slitPlane := by
        apply mem_slitPlane_iff.mpr
        left
        simpa only [neg_mul, neg_re, I_mul_re, neg_neg, sub_im, ofReal_im, zero_sub]
          using neg_pos.mpr hneg
      rw [if_neg hneg.not_gt, show (-1 : ℂ) * Real.pi * I = log (-I) - log (- -I) by
        rw [neg_neg, log_neg_I, log_I]; ring]
      exact simple_pole_limit hni (by rwa [neg_neg]) hrot
    · have hrot (t : ℝ) : I * ((t : ℂ) - z) ∈ slitPlane := by
        exact mem_slitPlane_iff.mpr (Or.inl (by simpa [I_mul_re] using hpos))
      rw [if_pos hpos, show (1 : ℂ) * Real.pi * I = log I - log (-I) by
        rw [log_I, log_neg_I]; ring]
      exact simple_pole_limit hi hni hrot
  · rw [if_neg hm]
    exact higher_pole_limit hz m hm

end PlanarHgas
