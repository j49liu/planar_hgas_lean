import PlanarHgas.QEComposition
import PlanarHgas.QEFamily
import PlanarHgas.Lyapunov
import PlanarHgas.Centre

/-!
# Fixed-degree decisions on invariant rays

A point of the unit circle is described by two real coordinates and one
polynomial equation. Projecting these coordinates decides the presence
of a ray and the radial sign on every ray. Lyapunov stability requires
the stronger uniform bound on the whole circle, including neighborhoods
of stationary rays. Its constant is a further real parameter.
-/

namespace PlanarHgas.QE

open Real

noncomputable section

variable {A : Type} {R : Subring (A → ℝ)} {d : ℕ}

private theorem regular_power {u : A → ℝ} (hu : Regular R u) (n : ℕ) :
    Regular R (fun a => (u a)^n) := by
  induction n with
  | zero => simpa using Regular.one R
  | succ n ih => simpa only [pow_succ] using ih.mul hu

private theorem regular_lt {u : A → ℝ} (hu : Regular R u) : Disc R (fun t => u t < 0) :=
  (hu.sign.map (· = -1)).congr (fun _ => propext (negative_iff _).symm)

private theorem regular_le {u v : A → ℝ} (hu : Regular R u) (hv : Regular R v) :
    Disc R (fun t => u t ≤ v t) :=
  ((regular_lt (hv.sub hu)).map Not).congr (fun _ => by simp)

private theorem regular_abs {u : A → ℝ} (hu : Regular R u) : Regular R (fun t => |u t|) := by
  refine (Regular.ite (regular_lt hu) hu.neg hu).congr ?_
  intro t
  by_cases h : u t < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

theorem regular_dense {a : A → Fin (d+1) → ℝ} (ha : ∀ i, Regular R (fun t => a t i))
    {x y : A → ℝ} (hx : Regular R x) (hy : Regular R y) :
    Regular R (fun t => dense d (a t) (x t) (y t)) :=
  Regular.sum Finset.univ (fun i t => a t i * (x t)^(d-i.val) * (y t)^i.val)
    (fun i => ((ha i).mul (regular_power hx _)).mul (regular_power hy _))

private def point (θ : ℝ) : ℂ := ⟨cos θ, sin θ⟩

private theorem point_of_unit (z : ℂ) (hz : z.re^2 + z.im^2 = 1) : point z.arg = z := by
  have hn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hz, sqrt_one]
  exact Complex.ext (by simpa only [hn,one_mul] using Complex.norm_mul_cos_arg z)
    (by simpa only [hn,one_mul] using Complex.norm_mul_sin_arg z)

private theorem unit_disc (R : Subring (A → ℝ)) :
    Disc (extendComplex R) (fun z => z.2.re^2 + z.2.im^2 = 1) := by
  have hx := regular_power (Regular.of_mem (extendComplex_re R)) 2
  have hy := regular_power (Regular.of_mem (extendComplex_im R)) 2
  exact (((hx.add hy).sub (.one _)).eqZero).congr (fun _ => propext sub_eq_zero)

private theorem exists_angle (hp : Projects) {P : A × ℂ → Prop}
    (h : Disc (extendComplex R) P) : Disc R (fun t => ∃ θ : ℝ, P (t, point θ)) := by
  refine (hp.exists_complex ((unit_disc R).zip h And)).congr ?_
  intro t
  apply propext
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨z.arg, by rwa [point_of_unit z hz]⟩
  · rintro ⟨θ,hθ⟩
    exact ⟨point θ, cos_sq_add_sin_sq θ, hθ⟩

private theorem forall_angle (hp : Projects) {P : A × ℂ → Prop}
    (h : Disc (extendComplex R) P) : Disc R (fun t => ∀ θ : ℝ, P (t, point θ)) :=
  ((exists_angle hp (h.map Not)).map Not).congr (fun _ => by simp)

variable {a b : A → Fin (d+1) → ℝ}

private def circleRadial (d : ℕ) (a b : A → Fin (d+1) → ℝ) (z : A × ℂ) : ℝ :=
  z.2.re * dense d (a z.1) z.2.re z.2.im + z.2.im * dense d (b z.1) z.2.re z.2.im

private def circleAngular (d : ℕ) (a b : A → Fin (d+1) → ℝ) (z : A × ℂ) : ℝ :=
  z.2.re * dense d (b z.1) z.2.re z.2.im - z.2.im * dense d (a z.1) z.2.re z.2.im

private theorem circle_rates (ha : ∀ i, Regular R (fun t => a t i))
    (hb : ∀ i, Regular R (fun t => b t i)) :
    Regular (extendComplex R) (circleRadial d a b) ∧
      Regular (extendComplex R) (circleAngular d a b) := by
  have hx := Regular.of_mem (extendComplex_re R)
  have hy := Regular.of_mem (extendComplex_im R)
  have hP := regular_dense (a := fun z : A × ℂ => a z.1)
    (fun i => (ha i).pullback Prod.fst (fun p => extendComplex_fst p.property)) hx hy
  have hQ := regular_dense (a := fun z : A × ℂ => b z.1)
    (fun i => (hb i).pullback Prod.fst (fun p => extendComplex_fst p.property)) hx hy
  exact ⟨(hx.mul hP).add (hy.mul hQ), (hx.mul hQ).sub (hy.mul hP)⟩

section CircleTests

variable (hp : Projects) (ha : ∀ i, Regular R (fun t => a t i))
    (hb : ∀ i, Regular R (fun t => b t i))

include hp ha hb

theorem disc_has_ray :
    Disc R (fun t => ∃ θ, angular (dense d (a t)) (dense d (b t)) θ = 0) :=
  exists_angle hp (circle_rates ha hb).2.eqZero

theorem disc_no_ray :
    Disc R (fun t => ∀ θ, angular (dense d (a t)) (dense d (b t)) θ ≠ 0) :=
  forall_angle hp ((circle_rates ha hb).2.eqZero.map Not)

theorem disc_ray_negative :
    Disc R (fun t => ∀ θ, angular (dense d (a t)) (dense d (b t)) θ = 0 →
      radial (dense d (a t)) (dense d (b t)) θ < 0) := by
  obtain ⟨hr,hw⟩ := circle_rates ha hb
  exact forall_angle hp (hw.eqZero.zip (regular_lt hr) (fun q r => q → r))

/-- A necessary condition on invariant rays. For a full stability test
use the uniform bound `disc_circleBound`. -/
theorem disc_ray_nonpositive :
    Disc R (fun t => ∀ θ, angular (dense d (a t)) (dense d (b t)) θ = 0 →
      radial (dense d (a t)) (dense d (b t)) θ ≤ 0) := by
  obtain ⟨hr,hw⟩ := circle_rates ha hb
  exact forall_angle hp (hw.eqZero.zip (regular_le hr (.zero _)) (fun q r => q → r))

theorem disc_circleBound :
    Disc R (fun t => circleBound (dense d (a t)) (dense d (b t))) := by
  obtain ⟨hr,hw⟩ := circle_rates (a := fun u : A × ℝ => a u.1)
    (b := fun u : A × ℝ => b u.1) (fun i => (ha i).fst) (fun i => (hb i).fst)
  have hc := Regular.of_mem (extend_snd R)
  have hc' : Regular (extendComplex (extend R)) (fun u => u.1.2) :=
    Regular.of_mem (extendComplex_fst (extend_snd R))
  have htest := forall_angle hp (regular_le hr (hc'.mul (regular_abs hw)))
  exact (hp ((regular_le (.zero _) hc).zip htest And)).congr
    (fun t => propext (circleBound_iff (dense d (a t)) (dense d (b t))).symm)

theorem disc_ray_gas_test :
    Disc R (fun t => (∃ θ, angular (dense d (a t)) (dense d (b t)) θ = 0) ∧
      ∀ θ, angular (dense d (a t)) (dense d (b t)) θ = 0 →
        radial (dense d (a t)) (dense d (b t)) θ < 0) :=
  (disc_has_ray hp ha hb).zip (disc_ray_negative hp ha hb) And

theorem disc_ray_lyapunov_test :
    Disc R (fun t => (∃ θ, angular (dense d (a t)) (dense d (b t)) θ = 0) ∧
      circleBound (dense d (a t)) (dense d (b t))) :=
  (disc_has_ray hp ha hb).zip (disc_circleBound hp ha hb) And

end CircleTests

section Dynamics

variable (hp : Projects) (hd : 0 < d) (ha : ∀ i, Regular R (fun t => a t i))
    (hb : ∀ i, Regular R (fun t => b t i))

include hp hd ha hb

theorem disc_ray_gas :
    Disc R (fun t => (∃ θ, angular (dense d (a t)) (dense d (b t)) θ = 0) ∧
      GAS (field (dense d (a t)) (dense d (b t)))) := by
  refine (disc_ray_gas_test hp ha hb).congr ?_
  intro t
  apply propext
  have he := dense_gas_iff hd (a t) (b t)
  dsimp only at he
  rw [he]
  constructor
  · exact fun h => ⟨h.1,Or.inl h⟩
  · rintro ⟨hz,h | h⟩
    · exact h
    · exact (not_exists.mpr h.1 hz).elim

theorem disc_ray_lyapunov :
    Disc R (fun t => (∃ θ, angular (dense d (a t)) (dense d (b t)) θ = 0) ∧
      Lyapunov (field (dense d (a t)) (dense d (b t)))) := by
  refine (disc_ray_lyapunov_test hp ha hb).congr ?_
  intro t
  apply propext
  exact and_congr_right fun hz => (dense_ray_lyapunov_iff hd (a t) (b t) hz).symm

omit hp ha hb in
/-- A centre has no invariant ray. This needs no elimination hypothesis. -/
theorem disc_ray_centre :
    Disc R (fun t => (∃ θ, angular (dense d (a t)) (dense d (b t)) θ = 0) ∧
      Centre (field (dense d (a t)) (dense d (b t)))) := by
  refine (Disc.const R False).congr ?_
  intro t
  apply propext
  exact iff_of_false id (fun h => not_exists.mpr ((dense_centre_iff hd _ _).mp h.2).1 h.1)

end Dynamics
end
end PlanarHgas.QE
