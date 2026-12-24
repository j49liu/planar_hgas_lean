import PlanarHgas.Criterion

/-! Rotating homogeneous fields for the reduction in Theorem 7.6. -/
namespace PlanarHgas
open Real

def spinX (U V : Component) (x y : ℝ) := x * U x y - y * V x y
def spinY (U V : Component) (x y : ℝ) := y * U x y + x * V x y

theorem spin_angular (U V : Component) (θ : ℝ) :
    angular (spinX U V) (spinY U V) θ = V (cos θ) (sin θ) := by
  unfold angular spinX spinY
  linear_combination V (cos θ) (sin θ) * (cos_sq_add_sin_sq θ)

theorem spin_radial (U V : Component) (θ : ℝ) :
    radial (spinX U V) (spinY U V) θ = U (cos θ) (sin θ) := by
  unfold radial spinX spinY
  linear_combination U (cos θ) (sin θ) * (cos_sq_add_sin_sq θ)

theorem spin_nonzero {V : Component} {d : ℕ}
    (hV : ∀ r x y : ℝ, V (r*x) (r*y) = r^d * V x y)
    (h0 : V 0 1 ≠ 0) (hne : ∀ t, V 1 t ≠ 0) (U : Component) (θ : ℝ) :
    angular (spinX U V) (spinY U V) θ ≠ 0 := by
  rw [spin_angular]
  by_cases hx : cos θ = 0
  · have hy : sin θ ≠ 0 := fun he => by simpa [hx, he] using (cos_sq_add_sin_sq θ)
    have h := hV (sin θ) 0 1
    rw [mul_zero, mul_one] at h
    rw [hx, h]
    exact mul_ne_zero (pow_ne_zero _ hy) h0
  · have h := hV (cos θ) 1 (sin θ / cos θ)
    rw [mul_one, mul_div_cancel₀ _ hx] at h
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ hx) (hne _)

variable {U V : Component} {d : ℕ}
  (hU : ∀ r x y : ℝ, U (r*x) (r*y) = r^d * U x y)
  (hV : ∀ r x y : ℝ, V (r*x) (r*y) = r^d * V x y)

include hU hV in
theorem spinX_homogeneous (r x y : ℝ) :
    spinX U V (r*x) (r*y) = r^(d+1) * spinX U V x y := by
  unfold spinX
  rw [hU, hV, pow_succ]
  ring

include hU hV in
theorem spinY_homogeneous (r x y : ℝ) :
    spinY U V (r*x) (r*y) = r^(d+1) * spinY U V x y := by
  unfold spinY
  rw [hU, hV, pow_succ]
  ring

end PlanarHgas
