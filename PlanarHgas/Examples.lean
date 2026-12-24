import PlanarHgas.Centre
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The two cubic examples of Section 4, evaluated directly on the unit circle. -/

namespace PlanarHgas

open Real

noncomputable section

-- Both fields have radial coefficient a x² + b y² and angular coefficient x² + y².
private def cubicP (a b : ℝ) : Component := fun x y =>
  x * (a * x ^ 2 + b * y ^ 2) - y * (x ^ 2 + y ^ 2)

private def cubicQ (a b : ℝ) : Component := fun x y =>
  y * (a * x ^ 2 + b * y ^ 2) + x * (x ^ 2 + y ^ 2)

private theorem cubic_angular (a b t : ℝ) : angular (cubicP a b) (cubicQ a b) t = 1 := by
  unfold angular cubicP cubicQ
  calc
    _ = (cos t ^ 2 + sin t ^ 2) ^ 2 := by ring
    _ = 1 := by rw [cos_sq_add_sin_sq, one_pow]

private theorem cubic_radial (a b t : ℝ) :
    radial (cubicP a b) (cubicQ a b) t = a * cos t ^ 2 + b * sin t ^ 2 := by
  unfold radial cubicP cubicQ
  calc
    _ = (cos t ^ 2 + sin t ^ 2) * (a * cos t ^ 2 + b * sin t ^ 2) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq, one_mul]

private theorem cubic_integral (a b : ℝ) :
    turnIntegral (cubicP a b) (cubicQ a b) = π * (a + b) := by
  have hc : Continuous (fun t : ℝ => a * cos t ^ 2) := by fun_prop
  have hs : Continuous (fun t : ℝ => b * sin t ^ 2) := by fun_prop
  simp only [turnIntegral, cubic_angular, abs_one, div_one, cubic_radial]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_sq, sin_two_pi, sin_zero]
  ring

private theorem cubic_classification (a b : ℝ) :
    (GAS (field (cubicP a b) (cubicQ a b)) ↔ a + b < 0) ∧
    (Centre (field (cubicP a b) (cubicQ a b)) ↔ a + b = 0) := by
  have hP (r x y : ℝ) : cubicP a b (r*x) (r*y) = r ^ (2 + 1 : ℕ) * cubicP a b x y := by
    unfold cubicP
    ring
  have hQ (r x y : ℝ) : cubicQ a b (r*x) (r*y) = r ^ (2 + 1 : ℕ) * cubicQ a b x y := by
    unfold cubicQ
    ring
  have hp : ContDiff ℝ 1 (fun z : Plane => cubicP a b z.1 z.2) := by unfold cubicP; fun_prop
  have hq : ContDiff ℝ 1 (fun z : Plane => cubicQ a b z.1 z.2) := by unfold cubicQ; fun_prop
  have hne (t : ℝ) : angular (cubicP a b) (cubicQ a b) t ≠ 0 :=
    (cubic_angular a b t).trans_ne one_ne_zero
  constructor
  · rw [gas_iff_polar_test hP hQ hp hq,
      or_iff_right (fun hr => (not_exists.mpr hne) hr.1), and_iff_right hne,
      cubic_integral]
    have h : π * (a + b) < π * 0 ↔ a + b < 0 := mul_lt_mul_iff_right₀ pi_pos
    simpa only [mul_zero] using h
  · rw [centre_iff hP hQ hp hq, and_iff_right hne, cubic_integral, mul_eq_zero,
      or_iff_right pi_pos.ne']

/-- First component of the example of Liu and Fitzsimmons. -/
def lfCubicP : Component := fun x y => 4*x^3 - x^2*y - 6*x*y^2 - y^3

def lfCubicQ : Component := fun x y => x^3 + 4*x^2*y + x*y^2 - 6*y^3

private theorem lf_components :
    lfCubicP = cubicP 4 (-6) ∧ lfCubicQ = cubicQ 4 (-6) := by
  constructor <;> funext x y <;> simp only [lfCubicP, lfCubicQ, cubicP, cubicQ] <;> ring

theorem lf_cubic_turn : turnIntegral lfCubicP lfCubicQ = -2 * π := by
  rw [lf_components.1, lf_components.2, cubic_integral]
  ring

/-- Global asymptotic stability of the explicit cubic. -/
theorem lf_cubic_gas : GAS (field lfCubicP lfCubicQ) := by
  rw [lf_components.1, lf_components.2, (cubic_classification 4 (-6)).1]
  norm_num

/-- Second example with an arbitrary real parameter. -/
def parameterCubicP (a : ℝ) : Component := fun x y => (a*x - y) * (x^2 + y^2)

def parameterCubicQ (a : ℝ) : Component := fun x y => (x + a*y) * (x^2 + y^2)

private theorem parameter_components (a : ℝ) :
    parameterCubicP a = cubicP a a ∧ parameterCubicQ a = cubicQ a a := by
  constructor <;> funext x y <;> simp only [parameterCubicP, parameterCubicQ, cubicP, cubicQ] <;> ring

theorem parameter_cubic_turn (a : ℝ) :
    turnIntegral (parameterCubicP a) (parameterCubicQ a) = 2 * π * a := by
  rw [(parameter_components a).1, (parameter_components a).2, cubic_integral]
  ring

theorem parameter_cubic_gas (a : ℝ) :
    GAS (field (parameterCubicP a) (parameterCubicQ a)) ↔ a < 0 := by
  rw [(parameter_components a).1, (parameter_components a).2, (cubic_classification a a).1]
  constructor <;> intro h <;> linarith

theorem parameter_cubic_centre (a : ℝ) :
    Centre (field (parameterCubicP a) (parameterCubicQ a)) ↔ a = 0 := by
  rw [(parameter_components a).1, (parameter_components a).2, (cubic_classification a a).2,
    add_self_eq_zero]

/-- At zero parameter, every nonzero point lies on a periodic orbit.
The angular speed of the orbit through (x,y) is x² + y². -/
theorem parameter_cubic_periodic {p : Plane} (hp : p ≠ 0) :
    PeriodicOrbit (field (parameterCubicP 0) (parameterCubicQ 0)) p := by
  obtain ⟨x,y⟩ := p
  let w := x ^ 2 + y ^ 2
  have hw : 0 < w := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => hp (Prod.ext hx hy)
      unfold w
      positivity
    · unfold w
      positivity
  let V := field (parameterCubicP 0) (parameterCubicQ 0)
  have hv : ContDiff ℝ 1 V := by
    unfold V field parameterCubicP parameterCubicQ
    fun_prop
  have hn : V (x,y) ≠ 0 := by
    intro he
    have h := Prod.mk.inj (show (-y * w, x * w) = (0,0) by
      simpa [V, field, parameterCubicP, parameterCubicQ, w] using he)
    exact hp (Prod.ext ((mul_eq_zero.mp h.2).resolve_right hw.ne')
      (neg_eq_zero.mp ((mul_eq_zero.mp h.1).resolve_right hw.ne')))
  let u (t : ℝ) := x * cos (w*t) - y * sin (w*t)
  let v (t : ℝ) := y * cos (w*t) + x * sin (w*t)
  let z (t : ℝ) := (u t, v t)
  have hz : z 0 = (x,y) := by simp [z,u,v]
  have hrad (t : ℝ) : (u t)^2 + (v t)^2 = w := by
    unfold u v
    calc
      _ = w * (cos (w*t)^2 + sin (w*t)^2) := by unfold w; ring
      _ = w := by rw [cos_sq_add_sin_sq, mul_one]
  have sol (T : ℝ) : Segment V z T := by
    refine ⟨(show Continuous z by unfold z u v; fun_prop).continuousOn, ?_⟩
    intro t _
    have d := (hasDerivAt_id' t).const_mul w
    have dc := d.cos
    have ds := d.sin
    change HasDerivAt z
      (((0 : ℝ)*u t-v t) * ((u t)^2+(v t)^2), (u t+0*v t) * ((u t)^2+(v t)^2)) t
    rw [hrad]
    apply HasDerivAt.prodMk
    · convert! (dc.const_mul x).fun_sub (ds.const_mul y) using 1
      unfold v
      ring
    · convert! (dc.const_mul y).fun_add (ds.const_mul x) using 1
      unfold u
      ring
  have ht : 0 < 2 * π / w := by positivity
  refine periodicOrbit_of_return hv hn (fun t h => ⟨h, z, hz, sol t⟩) ht ?_
  rw [(sol _).eq_trajectory hv hz (Set.right_mem_Icc.mpr ht.le)]
  simp [z, u, v, mul_div_cancel₀ _ hw.ne']

end
end PlanarHgas
