import PlanarHgas.QuasiBase
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.ProjIcc

/-! A continuous weighted angle along a nonvanishing solution segment. -/

namespace PlanarHgas.Quasi
open Set Real
open scoped NNReal

-- Uniqueness for a fixed smooth field multiplied by a continuous clock.
private theorem clock_unique {F : Plane → Plane} {a : ℝ → ℝ} {A t₀ : ℝ}
    {f g : ℝ → Plane} (hF : ContDiff ℝ 1 F) (ha : ContinuousOn a (Icc 0 A))
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (df : ∀ t ∈ Ioo 0 A, HasDerivAt f (a t • F (f t)) t)
    (dg : ∀ t ∈ Ioo 0 A, HasDerivAt g (a t • F (g t)) t)
    (ht₀ : t₀ ∈ Ioo 0 A) (heq : f t₀ = g t₀) : EqOn f g (Icc 0 A) := by
  let s := f '' Icc 0 A ∪ g '' Icc 0 A
  have hs : IsCompact s := (isCompact_Icc.image_of_continuousOn hf).union
    (isCompact_Icc.image_of_continuousOn hg)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hs hF.locallyLipschitz.locallyLipschitzOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hv (t : ℝ) (ht : t ∈ Ioo 0 A) :
      LipschitzOnWith (B.toNNReal * L) (fun z => a t • F z) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hAt : ‖a t‖ ≤ (B.toNNReal : ℝ) :=
      (hB t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal B)
    rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul hAt (by simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy)
      (norm_nonneg _) (by positivity)
  exact ODE_solution_unique_of_mem_Icc (v := fun t z => a t • F z) (s := fun _ => s)
    hv ht₀ hf df (fun t ht => Or.inl (mem_image_of_mem f (Ioo_subset_Icc_self ht)))
    hg dg (fun t ht => Or.inr (mem_image_of_mem g (Ioo_subset_Icc_self ht))) heq

variable {p q δ : ℕ} {P Q : Component} {u v : ℝ → ℝ} {T : ℝ}

-- Match a phase at an interior time. The two curves then solve the
-- same equation with the same clock, even if the clock vanishes.
private theorem circle_lift {X Y ω : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (h : Turn p q u v T) (cover : ∀ x y, OnS p q x y → ∃ t, u t = x ∧ v t = y)
    (hs : ∀ t ∈ Icc 0 A, OnS p q (X t) (Y t))
    (hX : ContinuousOn X (Icc 0 A)) (hY : ContinuousOn Y (Icc 0 A))
    (hc : ContinuousOn ω (Icc 0 A))
    (hd : ∀ t ∈ Ioo 0 A, HasDerivAt X (ω t * (-2 * p * Y t ^ (2 * p - 1))) t ∧
      HasDerivAt Y (ω t * (2 * q * X t ^ (2 * q - 1))) t) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 A) ∧
      (∀ t ∈ Icc 0 A, u (θ t) = X t ∧ v (θ t) = Y t) ∧
      ∀ t ∈ Ioo 0 A, HasDerivAt θ (ω t) t := by
  obtain ⟨t₀, ht₀⟩ := exists_between hA
  obtain ⟨a, hu, hv⟩ := cover _ _ (hs t₀ (Ioo_subset_Icc_self ht₀))
  let w := IccExtend hA.le ((Icc 0 A).restrict ω)
  have hw : Continuous w := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_restrict.mp hc)
  let θ (t : ℝ) := a + ∫ s in t₀..t, w s
  have dθ (t : ℝ) : HasDerivAt θ (w t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable t₀ t)
      hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_add a
  have hθ : Continuous θ := continuous_iff_continuousAt.mpr (fun t => (dθ t).continuousAt)
  have dw (t : ℝ) (ht : t ∈ Ioo 0 A) : HasDerivAt θ (ω t) t := by
    rw [← show w t = ω t from IccExtend_of_mem hA.le _ (Ioo_subset_Icc_self ht)]
    exact dθ t
  let F (z : Plane) := (-2 * p * z.2 ^ (2 * p - 1), 2 * q * z.1 ^ (2 * q - 1))
  have hF : ContDiff ℝ 1 F := by unfold F; fun_prop
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (h.du t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (h.dv t).continuousAt
  have he := clock_unique hF hc
    (((cu.comp hθ).prodMk (cv.comp hθ)).continuousOn) (hX.prodMk hY)
    (fun t ht => by
      have du := (h.du (θ t)).comp t (dw t ht)
      have dv := (h.dv (θ t)).comp t (dw t ht)
      rw [mul_comm _ (ω t)] at du dv
      exact du.prodMk dv)
    (fun t ht => (hd t ht).1.prodMk (hd t ht).2) (show t₀ ∈ Ioo 0 A from ht₀)
    (by simp [θ, hu, hv])
  exact ⟨θ, hθ.continuousOn, fun _ ht => Prod.mk.inj (he ht), dw⟩

-- Solve for the two normalized derivatives and the logarithmic radial
-- derivative from the scaled equations and the tangent constraint.
private theorem rates (hp : 0 < p) (hq : 0 < q) {X Y a b w m : ℝ}
    (hs : OnS p q X Y)
    (hx : a + p * X * w = m * P X Y) (hy : b + q * Y * w = m * Q X Y)
    (ht : q * X ^ (2 * q - 1) * a + p * Y ^ (2 * p - 1) * b = 0) :
    a = m * (K p q P Q X Y / (2 * p * q : ℝ)) * (-2 * p * Y ^ (2 * p - 1)) ∧
    b = m * (K p q P Q X Y / (2 * p * q : ℝ)) * (2 * q * X ^ (2 * q - 1)) ∧
    w = m * (N p q P Q X Y / (p * q : ℝ)) := by
  have hs' : X ^ (2 * q - 1) * X + Y ^ (2 * p - 1) * Y = 1 := by
    rw [pow_sub_one_mul (by omega : 2 * q ≠ 0), pow_sub_one_mul (by omega : 2 * p ≠ 0)]
    exact hs
  have hk : p * X * b - q * Y * a = m * K p q P Q X Y := by
    unfold K
    linear_combination (p * X) * hy - (q * Y) * hx
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination X * ht - Y ^ (2 * p - 1) * hk - (q * a) * hs'
  · field_simp
    linear_combination Y * ht + X ^ (2 * q - 1) * hk - (p * b) * hs'
  · unfold N
    field_simp
    linear_combination (q * X ^ (2 * q - 1)) * hx + (p * Y ^ (2 * p - 1)) * hy -
      ht - (p * q * w) * hs'

private theorem quotient_deriv {n : ℕ} (hn : 0 < n)
    {x r : ℝ → ℝ} {t c d : ℝ} (hr : 0 < r t)
    (dx : HasDerivAt x (r t ^ n * c) t) (dr : HasDerivAt r d t) :
    HasDerivAt (fun s => x s / r s ^ n) (c - n * (x t / r t ^ n) * (d / r t)) t := by
  convert! dx.fun_div (dr.fun_pow n) (pow_ne_zero n hr.ne') using 1
  rw [← pow_sub_one_mul hn.ne' (r t)]
  field_simp

private theorem normalized_onS (hp : 0 < p) (hq : 0 < q) (z : Plane)
    (hr : 0 < gauge p q z) :
    OnS p q (z.1 / gauge p q z ^ p) (z.2 / gauge p q z ^ q) := by
  have hg : gauge p q z ^ (2*p*q) = z.1^(2*q) + z.2^(2*p) := by
    unfold gauge
    rw [one_div, ← show ((2*p*q : ℕ) : ℝ) = 2*p*q by push_cast; rfl]
    exact Real.rpow_inv_natCast_pow (add_nonneg ((even_two_mul q).pow_nonneg _)
      ((even_two_mul p).pow_nonneg _)) (by positivity)
  rw [OnS, div_pow, div_pow, ← pow_mul, ← pow_mul, show p * (2*q) = 2*p*q by ring,
      show q * (2*p) = 2*p*q by ring, ← add_div, ← hg]
  exact div_self (pow_ne_zero _ hr.ne')

private theorem normalized_deriv {z : ℝ → Plane} {t : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (dx : HasDerivAt (fun s => (z s).1) (P (z t).1 (z t).2) t)
    (dy : HasDerivAt (fun s => (z s).2) (Q (z t).1 (z t).2) t)
    (hr : 0 < gauge p q (z t)) :
    let r (s : ℝ) := gauge p q (z s)
    let X (s : ℝ) := (z s).1 / r s ^ p
    let Y (s : ℝ) := (z s).2 / r s ^ q
    let ω := r t ^ δ * (K p q P Q (X t) (Y t) / (2 * p * q : ℝ))
    (HasDerivAt X (ω * (-2 * p * Y t ^ (2 * p - 1))) t ∧
      HasDerivAt Y (ω * (2 * q * X t ^ (2 * q - 1))) t) ∧
    HasDerivAt (fun s => Real.log (r s)) (r t ^ δ * (N p q P Q (X t) (Y t) / (p * q : ℝ))) t := by
  intro r X Y ω
  have hpow : (z t).1 ^ (2 * q) + (z t).2 ^ (2 * p) ≠ 0 := by
    intro he
    unfold gauge at hr
    rw [he, Real.zero_rpow (by positivity)] at hr
    exact lt_irrefl _ hr
  have dr : DifferentiableAt ℝ r t :=
    ((dx.fun_pow (2*q)).fun_add (dy.fun_pow (2*p))).differentiableAt.rpow_const (Or.inl hpow)
  have hs : (fun s => X s ^ (2 * q) + Y s ^ (2 * p)) =ᶠ[nhds t] fun _ => (1:ℝ) := by
    filter_upwards [dr.continuousAt.eventually (lt_mem_nhds hr)] with s hs
    exact normalized_onS hp hq (z s) hs
  have hx : r t ^ p * X t = (z t).1 := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hy : r t ^ q * Y t = (z t).2 := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hpx := Weight.scale hP (r t) (X t) (Y t)
  have hqy := Weight.scale hQ (r t) (X t) (Y t)
  rw [hx, hy, pow_add, mul_assoc] at hpx hqy
  rw [hpx] at dx
  rw [hqy] at dy
  let w := deriv r t / r t
  let a := r t ^ δ * P (X t) (Y t) - p * X t * w
  let b := r t ^ δ * Q (X t) (Y t) - q * Y t * w
  have dX : HasDerivAt X a t := quotient_deriv hp hr dx dr.hasDerivAt
  have dY : HasDerivAt Y b t := quotient_deriv hq hr dy dr.hasDerivAt
  have ht := ((dX.fun_pow (2 * q)).fun_add (dY.fun_pow (2 * p))).unique
    ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hs)
  push_cast at ht
  have htan : q * X t ^ (2 * q - 1) * a + p * Y t ^ (2 * p - 1) * b = 0 := by
    linear_combination ht / 2
  obtain ⟨h₁, h₂, h₃⟩ := rates (P := P) (Q := Q) (a := a) (b := b) (w := w) (m := r t ^ δ)
    hp hq (show OnS p q (X t) (Y t) from hs.eq_of_nhds)
    (sub_add_cancel _ _) (sub_add_cancel _ _) htan
  rw [h₁] at dX
  rw [h₂] at dY
  rw [← h₃]
  exact ⟨⟨dX, dY⟩, dr.hasDerivAt.log hr.ne'⟩

/-- Every nonvanishing segment admits a real angular lift in physical
time, including through either axis and at angular zeros. -/
theorem polar_lift (hp : 0 < p) (hq : 0 < q)
    (hP : Weight p q ↑(p + δ) P) (hQ : Weight p q ↑(q + δ) Q)
    (h : Turn p q u v T) (cover : ∀ x y, OnS p q x y → ∃ t, u t = x ∧ v t = y) :
    Lift p q δ P Q u v := by
  intro z A hA hz hr r
  let X (s : ℝ) := (z s).1 / r s ^ p
  let Y (s : ℝ) := (z s).2 / r s ^ q
  let ω (s : ℝ) := r s ^ δ * (K p q P Q (X s) (Y s) / (2 * p * q : ℝ))
  obtain ⟨hx, hy, hd⟩ := hz.solves
  have cr : ContinuousOn r (Icc 0 A) :=
    ((hx.pow (2*q)).add (hy.pow (2*p))).rpow_const (fun _ _ => Or.inr (by positivity))
  have hX : ContinuousOn X (Icc 0 A) := hx.div (cr.pow p) (fun t ht => pow_ne_zero _ (hr t ht).ne')
  have hY : ContinuousOn Y (Icc 0 A) := hy.div (cr.pow q) (fun t ht => pow_ne_zero _ (hr t ht).ne')
  have hω : ContinuousOn ω (Icc 0 A) :=
    (cr.pow δ).mul (((weight_K hP hQ).continuous.comp_continuousOn (hX.prodMk hY)).div_const _)
  have hs (t : ℝ) (ht : t ∈ Icc 0 A) : OnS p q (X t) (Y t) :=
    normalized_onS hp hq (z t) (hr t ht)
  have d (t : ℝ) (ht : t ∈ Ioo 0 A) :=
    normalized_deriv (z := z) hp hq hP hQ (hd t ht).1 (hd t ht).2 (hr t (Ioo_subset_Icc_self ht))
  obtain ⟨θ, hθ, he, dθ⟩ := circle_lift hA h cover hs hX hY hω (fun t ht => (d t ht).1)
  refine ⟨θ, hθ, ?_, ?_⟩
  · intro t ht
    rw [(he t ht).1, (he t ht).2]
    exact ⟨(mul_div_cancel₀ _ (pow_ne_zero _ (hr t ht).ne')).symm,
      (mul_div_cancel₀ _ (pow_ne_zero _ (hr t ht).ne')).symm⟩
  · intro t ht
    obtain ⟨hu, hv⟩ := he t (Ioo_subset_Icc_self ht)
    rw [ang, rad, hu, hv]
    exact ⟨dθ t ht, (d t ht).2⟩

end PlanarHgas.Quasi
