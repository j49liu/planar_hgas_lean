import PlanarHgas.QuasiPullback
import PlanarHgas.QuasiCriterion
import PlanarHgas.QuasiPeriodic

/-! The nilpotent examples of Section 8. -/
namespace PlanarHgas.Quasi
open Real

noncomputable section

def nilP (a : ℝ) : Component := fun x y => -y + a*x^2
def nilQ (b : ℝ) : Component := fun x y => x^3 + b*x*y

theorem nil_weights (a b : ℝ) :
    Weight 1 2 ↑(1+1 : ℕ) (nilP a) ∧ Weight 1 2 ↑(2+1 : ℕ) (nilQ b) := by
  constructor
  · simpa [nilP] using
      (Weight.monomial (p := 1) (q := 2) (k := 2) (-1) 0 1 (by decide)).add
        (Weight.monomial a 2 0 (by decide))
  · simpa [nilQ] using
      (Weight.monomial (p := 1) (q := 2) (k := 3) 1 3 0 (by decide)).add
        (Weight.monomial b 1 1 (by decide))

theorem nil_angular (a b x y : ℝ) :
    K 1 2 (nilP a) (nilQ b) x y = x^4 + (b-2*a)*x^2*y + 2*y^2 := by
  simp [K,nilP,nilQ]
  ring

theorem nil_rotating (a b : ℝ) :
    Rotating 1 2 (nilP a) (nilQ b) ↔ (b-2*a)^2 < 8 := by
  let c := b-2*a
  constructor
  · intro hr
    by_contra! h
    let t := (-c + √(c^2-8)) / 4
    have ht : 1 + c*t + 2*t^2 = 0 := by
      unfold t
      linear_combination (1/8) * Real.sq_sqrt (show 0 ≤ c^2-8 from sub_nonneg.mpr h)
    let X := (√(1+t^2))⁻¹
    have hx : 0 < X := by unfold X; positivity
    have hxy : X^2 + (X*t)^2 = 1 := by
      rw [mul_pow, ← mul_one_add, show X^2 = (1+t^2)⁻¹ by
        unfold X
        rw [inv_pow, Real.sq_sqrt (by positivity)], inv_mul_cancel₀ (by positivity)]
    obtain ⟨x,y,hS,he,hf⟩ := (circle_image (p := 1) (q := 2) (by decide) (by decide)
      X (X*t)).mpr ⟨hxy,fun _ => hx.le,fun hn => (by decide : ¬ Even 1) hn |>.elim⟩
    rw [pow_one] at hf
    apply hr x y hS
    rw [nil_angular, show x^4 = (x^2)^2 by ring, he, hf]
    change X^2 + c * X * (X*t) + 2*(X*t)^2 = 0
    linear_combination X^2 * ht
  · intro h x y hs
    change x^4 + y^2 = 1 at hs
    rw [nil_angular]
    by_cases hx : x = 0
    · subst x
      norm_num at hs ⊢
      rcases hs with hs|hs <;> linarith
    have hh := mul_pos (sub_pos.mpr h) (show 0 < x^4 by positivity)
    nlinarith only [hh, sq_nonneg (4*y + (b-2*a)*x^2)]

theorem nil_periodic {a b : ℝ} (ha : (b-2*a)^2 < 8) {z : Plane} (hz : z ≠ 0) :
    PeriodicOrbit (field (nilP a) (nilQ b)) z := by
  obtain ⟨hP,hQ⟩ := nil_weights a b
  have hr := (nil_rotating a b).mpr ha
  obtain ⟨u,v,L,h,pu,pv,cover⟩ := exists_covering_turn (p := 1) (q := 2) (by decide) (by decide)
  have lift := polar_lift (by decide) (by decide) hP hQ h cover
  exact periodic_of_zero_turn (by decide) (by decide) hP hQ lift h pu pv hr
    (even_turn_zero (by decide) (by decide) (by decide) (by decide) hP hQ hr h) hz

theorem nil_centre {a b : ℝ} (ha : (b-2*a)^2 < 8) :
    Centre (field (nilP a) (nilQ b)) :=
  ⟨by simp [field,nilP,nilQ], 1, one_pos, fun _ hz _ => nil_periodic ha hz⟩

theorem nil_not_gas (a b : ℝ) : ¬ GAS (field (nilP a) (nilQ b)) := by
  obtain ⟨hP,hQ⟩ := nil_weights a b
  by_cases hr : Rotating 1 2 (nilP a) (nilQ b)
  · have hn : ((1,0) : Plane) ≠ 0 := by simp
    exact (nil_periodic ((nil_rotating a b).mp hr) hn).not_gas (hP.smooth.prodMk hQ.smooth) hn
  rw [nonrotating_gas (by decide) (by decide) hP hQ hr]
  unfold Rotating at hr
  push Not at hr
  obtain ⟨x,y,hs,hk⟩ := hr
  intro hg
  have h₁ := hg x y hs hk
  have h₂ := hg (-x) y (by norm_num [OnS] at hs ⊢; linarith)
    (by rw [nil_angular] at hk ⊢; linarith)
  norm_num [N,nilP,nilQ] at h₁ h₂
  linarith

theorem nil_counterexample : Centre (field (nilP 1) (nilQ 0)) ∧ (2:ℝ)*1+0 ≠ 0 :=
  ⟨nil_centre (by norm_num), by norm_num⟩

def oddP : Component := fun _ y => y
def oddQ : Component := fun x y => -x^5 - x^2*y

def oddReduction : Reduction 1 3 1 oddP oddQ := by
  refine ⟨fun _ y => y, fun x y => -x-y, ?_, ?_, ?_, ?_⟩
  · simpa using (Weight.monomial (p := 1) (q := 1) (k := 1) 1 0 1 (by decide))
  · simpa [sub_eq_add_neg] using
      (Weight.monomial (p := 1) (q := 1) (k := 1) (-1) 1 0 (by decide)).add
      (Weight.monomial (-1) 0 1 (by decide))
  · simp [oddP]
  · intro x y
    norm_num [oddQ]
    ring

theorem odd_reduced_field (x y : ℝ) :
    oddReduction.G₁ x y = 3*y ∧ oddReduction.G₂ x y = -x-y := by
  norm_num [Reduction.G₁, Reduction.G₂, oddReduction]

theorem odd_angular_neg {x y : ℝ} (hn : (x,y) ≠ (0,0)) : K 1 3 oddP oddQ x y < 0 := by
  norm_num [K,oddP,oddQ]
  have hp : 0 < x^6 + y^2 := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => hn (Prod.ext hx hy)
      positivity
    · positivity
  nlinarith only [hp, sq_nonneg (x^3+y), sq_nonneg y]

private def H (t : ℝ) := cos t ^ 2 + cos t * sin t + 3 * sin t ^ 2
private def J (t : ℝ) := 2*cos t*sin t - sin t^2

private theorem H_pos (t : ℝ) : 0 < H t := by
  unfold H
  nlinarith only [cos_sq_add_sin_sq t, sq_nonneg (cos t + sin t), sq_nonneg (sin t)]

-- On the unit circle H' = 2J + 1. The radial integrand J/H is
-- strictly below (log H)'/2, whose integral vanishes.
private theorem odd_negative : (∫ t in (0:ℝ)..2*π, oddReduction.integrand t) < 0 := by
  have he : oddReduction.integrand = fun t => J t / H t := by
    funext t
    have hk : oddReduction.Kcirc (cos t) (sin t) = -H t := by
      norm_num [oddReduction, Reduction.Kcirc, Reduction.G₁, Reduction.G₂,H]
      ring
    rw [Reduction.integrand, hk, abs_neg, abs_of_pos (H_pos t)]
    norm_num [oddReduction, Reduction.Ncirc, Reduction.G₁, Reduction.G₂,J]
    ring
  let g (t : ℝ) := (J t + 1/2) / H t
  have hc : Continuous H := by unfold H; fun_prop
  have hj : Continuous J := by unfold J; fun_prop
  have cg : Continuous g := (hj.add continuous_const).div hc (fun t => (H_pos t).ne')
  have dg (t : ℝ) : HasDerivAt (fun s => log (H s)/2) (g t) t := by
    have dx := hasDerivAt_cos t
    have dy := hasDerivAt_sin t
    have dh : HasDerivAt H (2*J t+1) t := by
      convert! ((dx.fun_pow 2).fun_add (dx.fun_mul dy)).fun_add ((dy.fun_pow 2).const_mul 3) using 1
      unfold J
      norm_num
      linarith only [cos_sq_add_sin_sq t]
    convert! ((dh.log (H_pos t).ne').div_const 2) using 1
    unfold g
    ring
  have hz : (∫ t in (0:ℝ)..2*π, g t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dg t)
      (cg.intervalIntegrable _ _)]
    simp [H]
  have hl (t : ℝ) : J t / H t < g t :=
    div_lt_div_of_pos_right (by linarith) (H_pos t)
  rw [he]
  apply LT.lt.trans_eq _ hz
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    two_pi_pos (hj.div hc (fun t => (H_pos t).ne')).continuousOn cg.continuousOn
    (fun t _ => (hl t).le) ⟨0,Set.left_mem_Icc.mpr two_pi_pos.le,hl 0⟩

theorem odd_nilpotent_gas : GAS (field oddP oddQ) := by
  obtain ⟨hP,hQ⟩ := oddReduction.weights (δ := 2) (by decide) (by decide) (by decide)
  have hr : Rotating 1 3 oddP oddQ := by
    intro x y hs
    apply (odd_angular_neg _).ne
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    norm_num [OnS] at hs
  obtain ⟨_,_,_,h,_,_,hg⟩ := rotating_gas (by decide) (by decide) hP hQ hr
  exact hg.mpr ((oddReduction.odd_integral_neg (by decide) (by decide) hr h).mpr odd_negative)

end
end PlanarHgas.Quasi
