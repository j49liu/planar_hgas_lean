import PlanarHgas.Centre
import PlanarHgas.Lyapunov
import PlanarHgas.Chart
import PlanarHgas.Intsign

/-! The three dynamical tests in a common orientation of the integral. -/
namespace PlanarHgas
open Real MeasureTheory Polynomial

theorem dense_even_ray {d : ℕ} (he : Even d) (a b : Fin (d+1) → ℝ) :
    ∃ θ, angular (dense d a) (dense d b) θ = 0 := by
  let Ω := angular (dense d a) (dense d b)
  have hc : Continuous Ω := continuous_angular (dense_smooth _ a).continuous (dense_smooth _ b).continuous
  have h (c : Fin (d+1) → ℝ) : dense d c (-1) 0 = dense d c 1 0 := by
    simpa only [mul_one, mul_zero, he.neg_one_pow, one_mul] using dense_homogeneous d c (-1) 1 0
  have hπ : Ω π = -Ω 0 := by simp [Ω, angular, h]
  have hz : (0 : ℝ) ∈ Set.uIcc (Ω 0) (Ω π) := by
    rw [hπ]
    rcases le_total (Ω 0) 0 with h | h
    · exact Set.mem_uIcc_of_le h (neg_nonneg.mpr h)
    · exact Set.mem_uIcc_of_ge (neg_nonpos.mpr h) h
  obtain ⟨θ, _, he⟩ := intermediate_value_uIcc hc.continuousOn hz
  exact ⟨θ,he⟩

theorem dense_even_not_centre {d : ℕ} (hd : 0 < d) (he : Even d) (a b : Fin (d+1) → ℝ) :
    ¬ Centre (field (dense d a) (dense d b)) := by
  intro h
  obtain ⟨θ, hz⟩ := dense_even_ray he a b
  exact ((dense_centre_iff hd a b).mp h).1 θ hz

/-- A single sign comparison separates the three outcomes in the rotating case. -/
theorem rotating_tests {P Q : Component} {k : ℕ} {J : ℝ}
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))
    (hne : ∀ θ, angular P Q θ ≠ 0) (hj : turnIntegral P Q = -2 * J) :
    (GAS (field P Q) ↔ 0 < J) ∧ (Lyapunov (field P Q) ↔ 0 ≤ J) ∧
      (Centre (field P Q) ↔ J = 0) := by
  have hgas := gas_iff_polar_test hP hQ hp hq
  rw [or_iff_right (fun h => not_exists.mpr hne h.1), and_iff_right hne] at hgas
  rw [hgas, rotating_lyapunov_iff hP hQ hp hq hne, centre_iff hP hQ hp hq, and_iff_right hne, hj]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith

/-- For a field without invariant rays, the degree is automatically odd.
Orient the numerator as in the reduction to INTSIGN. -/
theorem dense_rotating_tests {d : ℕ} (hd : 0 < d) (a b : Fin (d+1) → ℝ)
    (hne : ∀ θ, angular (dense d a) (dense d b) θ ≠ 0) :
    let V := field (dense d a) (dense d b)
    let σ : ℝ := if 0 < (polyB d a b).eval 0 then 1 else -1
    let J := ∫ t : ℝ, (-σ * (polyA d a b).eval t) / (polyD d a b).eval t
    (GAS V ↔ 0 < J) ∧ (Lyapunov V ↔ 0 ≤ J) ∧ (Centre V ↔ J = 0) := by
  have odd : Odd d := d.even_or_odd.resolve_left fun he =>
    not_exists.mpr hne (dense_even_ray he a b)
  cases d with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ k =>
    intro V σ J
    apply rotating_tests (dense_homogeneous _ a) (dense_homogeneous _ b)
      (dense_smooth _ a) (dense_smooth _ b) hne
    obtain ⟨_, _, _, _, _, _, h⟩ := dense_tangent odd a b hne
    unfold J
    simp_rw [mul_div_assoc (-σ)]
    rw [integral_const_mul, h]
    unfold σ
    ring

/-- The same three comparisons for the rotating field constructed from
any proper rational integrand with degree gap at least two and no real poles. -/
theorem intsign_tests {A D : ℝ[X]} (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hne : ∀ t : ℝ, D.eval t ≠ 0) :
    let U := numeratorForm A D
    let V := homogenize D.natDegree D
    let F := field (spinX U V) (spinY U V)
    let J := ∫ t : ℝ, A.eval t / D.eval t
    (GAS F ↔ 0 < J) ∧ (Lyapunov F ↔ 0 ≤ J) ∧ (Centre F ↔ J = 0) := by
  intro U V F J
  have hu : ∀ r x y, U (r*x) (r*y) = r^D.natDegree * U x y := dense_homogeneous _ _
  have hv : ∀ r x y, V (r*x) (r*y) = r^D.natDegree * V x y := dense_homogeneous _ _
  have cu : ContDiff ℝ 1 (fun p : Plane => U p.1 p.2) := dense_smooth _ _
  have cv : ContDiff ℝ 1 (fun p : Plane => V p.1 p.2) := dense_smooth _ _
  obtain ⟨rot, _, hi, _⟩ := intsign_field h hne
  exact rotating_tests (spinX_homogeneous hu hv) (spinY_homogeneous hu hv)
    ((contDiff_fst.mul cu).sub (contDiff_snd.mul cv))
    ((contDiff_snd.mul cu).add (contDiff_fst.mul cv)) rot hi

end PlanarHgas
