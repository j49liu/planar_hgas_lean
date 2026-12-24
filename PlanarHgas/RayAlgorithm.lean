import PlanarHgas.GasInput
import PlanarHgas.RayCharts
import PlanarHgas.RaySturm

/-! An executable test for Lyapunov stability when an invariant ray
exists. Reversing the coefficient arrays exchanges the coordinate axes.
Testing both signs on each chart handles odd and even degrees. -/

namespace PlanarHgas.GasInput
open DenseRat RayTest Polynomial Real

variable {d : ℕ} (a b : Fin (d+1) → ℚ)

/-- The invariant-ray detector works in both parities. -/
theorem hasRay_iff_angular :
    hasRay a b = true ↔
      ∃ θ, angular (dense d (realCoeffs a)) (dense d (realCoeffs b)) θ = 0 := by
  let P := dense d (realCoeffs a)
  let Q := dense d (realCoeffs b)
  have hP := dense_homogeneous d (realCoeffs a)
  have hQ := dense_homogeneous d (realCoeffs b)
  rw [hasRay_spec]
  simp only [polyB_eval]
  change (P 0 1 = 0 ∨ ∃ t, Q 1 t - t * P 1 t = 0) ↔ ∃ θ, angular P Q θ = 0
  constructor
  · rintro (h | ⟨t,h⟩)
    · exact ⟨π/2, by simp [angular, h]⟩
    · refine ⟨arctan t, ?_⟩
      rw [(chart_rates hP hQ t).2]
      exact mul_eq_zero_of_right _ h
  rintro ⟨θ,hθ⟩
  let x := cos θ
  let y := sin θ
  have hxy : x^2 + y^2 = 1 := cos_sq_add_sin_sq θ
  change K P Q x y = 0 at hθ
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun h => by simp [h,hx] at hxy
    have h : y^(d+1) * K P Q 0 1 = 0 := by
      rw [← K_scale hP hQ, mul_zero, mul_one]
      rwa [hx] at hθ
    have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hy)
    exact Or.inl (by simpa [K] using hz)
  · have h : x^(d+1) * K P Q 1 (y/x) = 0 := by
      rw [← K_scale hP hQ, mul_one, mul_div_cancel₀ _ hx]
      exact hθ
    have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx)
    exact Or.inr ⟨y/x,by simpa [K] using hz⟩

def faceStable (s : ℚ) : Bool :=
  dominated (scale (s^(d+1)) (radialList a b)) (scale (s^(d+1)) (angularList a b))

theorem faceStable_spec (s : ℚ) :
    faceStable a b s = true ↔
      Face (dense d (realCoeffs a)) (dense d (realCoeffs b)) (s : ℝ) := by
  let P := dense d (realCoeffs a)
  let Q := dense d (realCoeffs b)
  have hP := dense_homogeneous d (realCoeffs a)
  have hQ := dense_homogeneous d (realCoeffs b)
  have h₁ : (poly (scale (s^(d+1)) (radialList a b))).eval =
      fun t => H P Q (s : ℝ) (s*t) := by
    funext t
    have h := H_scale hP hQ (s : ℝ) 1 t
    rw [mul_one] at h
    rw [h, poly_scale, radialList_eq, eval_mul, eval_C, Rat.cast_pow, polyA_eval]
    simp [H]
  have h₂ : (poly (scale (s^(d+1)) (angularList a b))).eval =
      fun t => K P Q (s : ℝ) (s*t) := by
    funext t
    have h := K_scale hP hQ (s : ℝ) 1 t
    rw [mul_one] at h
    rw [h, poly_scale, angularList_eq, eval_mul, eval_C, Rat.cast_pow, polyB_eval]
    simp [K]
  rw [faceStable, dominated_spec, h₁, h₂]
  rfl

def bothFaces : Bool := faceStable a b 1 && faceStable a b (-1)

theorem bothFaces_spec :
    bothFaces a b = true ↔ Faces (dense d (realCoeffs a)) (dense d (realCoeffs b)) := by
  simp only [bothFaces, Bool.and_eq_true, faceStable_spec, Rat.cast_neg, Rat.cast_one, Faces]

def reverseCoeffs (a : Fin (d+1) → ℚ) : Fin (d+1) → ℚ := fun i => a i.rev

theorem reverseCoeffs_spec :
    dense d (realCoeffs (reverseCoeffs a)) = RayTest.flip (dense d (realCoeffs a)) := by
  funext x y
  unfold dense RayTest.flip
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  change realCoeffs a i.rev * x^(d-i.val) * y^i.val =
    realCoeffs a i.rev * y^(d-i.rev.val) * x^i.rev.val
  rw [show i.rev.val = d-i.val by rw [Fin.val_rev]; omega,
    Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt), mul_right_comm]

/-- Test the bound on the entire circle, including axes and common zeros. -/
def raysStable : Bool := bothFaces a b && bothFaces (reverseCoeffs b) (reverseCoeffs a)

theorem raysStable_iff_circleBound :
    raysStable a b = true ↔ circleBound (dense d (realCoeffs a)) (dense d (realCoeffs b)) := by
  rw [raysStable, Bool.and_eq_true, bothFaces_spec, bothFaces_spec, reverseCoeffs_spec,
    reverseCoeffs_spec, circleBound_iff_faces (dense_homogeneous d _) (dense_homogeneous d _)]

theorem raysStable_spec (hd : 0 < d) (hr : hasRay a b = true) :
    raysStable a b = true ↔ Lyapunov (field (dense d (realCoeffs a)) (dense d (realCoeffs b))) := by
  rw [raysStable_iff_circleBound, dense_ray_lyapunov_iff hd _ _ ((hasRay_iff_angular a b).mp hr)]

end PlanarHgas.GasInput
