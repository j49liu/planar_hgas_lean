import PlanarHgas.RotatingCentre
import PlanarHgas.CentreRay

/-! The dynamical part of Corollary 9.2. -/
namespace PlanarHgas
open Set Real

variable {P Q : Component} {k : ℕ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))

include hP hQ hp hq in
theorem centre_iff : Centre (field P Q) ↔
    (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q = 0 := by
  refine ⟨fun h => ?_, fun h => centre_of_zero_turn hP hQ hp hq h.1 h.2⟩
  have hne := centre_no_ray hP hQ hp hq h
  obtain ⟨_, δ, hd, hper⟩ := h
  let p : Plane := (δ / 2, 0)
  have hn : p ≠ 0 := fun h => (half_pos hd).ne' (congrArg Prod.fst h)
  have hr : length2 p = δ / 2 := by simp [p, length2, radius, sqrt_sq (half_pos hd).le]
  exact ⟨hne, zero_turn_of_periodic hP hQ hp hq hne hn (hper p hn (hr.trans_lt (half_lt_self hd)))⟩

/-- The centre criterion for every positive degree. -/
theorem dense_centre_iff {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ) :
    let P := dense d a
    let Q := dense d b
    Centre (field P Q) ↔ (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q = 0 := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ k =>
    exact centre_iff (dense_homogeneous _ a) (dense_homogeneous _ b)
      (dense_smooth _ a) (dense_smooth _ b)

/-- In the rotating case, the only Lyapunov stable fields that fail
to attract all initial states are centres. -/
theorem rotating_stability {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ)
    (hne : ∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :
    let V := field (dense d a) (dense d b)
    Lyapunov V ↔ GAS V ∨ Centre V := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ k =>
    have hgas := dense_gas_iff hd a b
    have hcen := dense_centre_iff hd a b
    dsimp only at hgas hcen ⊢
    have hno := not_exists.mpr hne
    rw [or_iff_right (fun h => hno h.1), and_iff_right hne] at hgas
    rw [rotating_lyapunov_iff (dense_homogeneous _ a) (dense_homogeneous _ b)
      (dense_smooth _ a) (dense_smooth _ b) hne, hgas, hcen,
      and_iff_right hne, le_iff_lt_or_eq]

end PlanarHgas
