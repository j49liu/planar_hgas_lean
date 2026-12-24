import PlanarHgas.Confinement
import PlanarHgas.Decay
import PlanarHgas.Polar
import PlanarHgas.Rotation

/-! Uniform estimates in physical time along nonvanishing solution segments. -/

namespace PlanarHgas
open Set

/-- The change in log radius over a forward turn when the angular rate has no zeros. -/
noncomputable def turnIntegral (P Q : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi, radial P Q θ / |angular P Q θ|

-- The chain rule leaves the same factor r^k in both terms.
theorem corrected_rate {F f θ r : ℝ → ℝ} {t R Ω : ℝ} {k : ℕ}
    (dF : ∀ u, HasDerivAt F (f u) u)
    (dθ : HasDerivAt θ (r t ^ k * Ω) t)
    (dr : HasDerivAt (fun s => Real.log (r s)) (r t ^ k * R) t) :
    HasDerivAt (fun s => Real.log (r s) - F (θ s))
      (r t ^ k * (R - Ω * f (θ t))) t := by
  convert! dr.fun_sub ((dF (θ t)).comp t dθ) using 1
  ring

theorem potential_difference {F : ℝ → ℝ} {M : ℝ} (hM : ∀ θ, |F θ| ≤ M)
    (a b : ℝ) : |F a - F b| ≤ M + M :=
  (abs_sub _ _).trans (add_le_add (hM a) (hM b))

variable {P Q : ℝ → ℝ → ℝ} {k : ℕ}

/-- Negative radial rates on invariant rays or a negative rotation integral
give a uniform radius bound and a time estimate away from the origin. -/
theorem polar_decay
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : ℝ × ℝ => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : ℝ × ℝ => Q z.1 z.2))
    (good : ((∃ θ, angular P Q θ = 0) ∧ ∀ θ, angular P Q θ = 0 → radial P Q θ < 0) ∨
      ((∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q < 0)) :
    ∃ M c : ℝ, c < 0 ∧ ∀ (x y : ℝ → ℝ) (T : ℝ), 0 < T → Solves P Q x y T →
      (∀ t ∈ Icc 0 T, 0 < radius (x t) (y t)) →
      radius (x T) (y T) ≤ Real.exp M * radius (x 0) (y 0) ∧
      ∀ δ : ℝ, 0 < δ → (∀ t ∈ Icc 0 T, δ ≤ radius (x t) (y t)) →
        Real.log (radius (x T) (y T)) ≤ Real.log (radius (x 0) (y 0)) + M + δ ^ k * c * T := by
  have hR := continuous_radial hp.continuous hq.continuous
  have hΩ := contDiff_angular hp hq
  -- Both cases supply a potential with uniformly bounded change along each trajectory.
  have pot : ∃ (F f : ℝ → ℝ) (M c : ℝ), (∀ θ, HasDerivAt F (f θ) θ) ∧ c < 0 ∧
      (∀ θ, radial P Q θ - angular P Q θ * f θ ≤ c) ∧
      ∀ (a θ : ℝ → ℝ) (T : ℝ), 0 < T → ContinuousOn a (Icc 0 T) →
        ContinuousOn θ (Icc 0 T) →
        (∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * angular P Q (θ t)) t) →
        |F (θ T) - F (θ 0)| ≤ M := by
    rcases good with ⟨hz, hneg⟩ | ⟨hne, hi⟩
    · exact ray_potential hR hΩ (periodic_radial P Q) (periodic_angular P Q) hz hneg
    · obtain ⟨F, f, M, c, dF, hM, heq, hsign⟩ := rotation_potential hR hΩ.continuous
        (periodic_radial P Q) (periodic_angular P Q) hne
      exact ⟨F, f, M + M, c, dF, hsign.mpr hi, fun θ => (heq θ).le,
        fun _ θ T _ _ _ _ => potential_difference hM (θ T) (θ 0)⟩
  obtain ⟨F, f, M, c, dF, hc, hrate, hchange⟩ := pot
  refine ⟨M, c, hc, ?_⟩
  intro x y T ht sol hn
  let r (t : ℝ) := radius (x t) (y t)
  have hr : ContinuousOn r (Icc 0 T) :=
    continuous_radius.comp_continuousOn (sol.1.prodMk sol.2.1)
  obtain ⟨θ, hθ, _, hd⟩ := polar_lift hP hQ hp.continuous hq.continuous ht sol hn
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun u => (dF u).continuousAt
  have hg : ContinuousOn (fun t => F (θ t)) (Icc 0 T) := hF.comp_continuousOn hθ
  have hm := hchange (fun t => r t ^ k) θ T ht (hr.pow k) hθ (fun t h => (hd t h).1)
  have hderiv (t) (h : t ∈ Ioo 0 T) : ∃ v : ℝ,
      HasDerivAt (fun s => Real.log (r s) - F (θ s)) v t ∧ v ≤ r t ^ k * c := by
    obtain ⟨dθ, dr⟩ := hd t h
    exact ⟨_, corrected_rate (r := r) dF dθ dr,
      mul_le_mul_of_nonneg_left (hrate (θ t)) (pow_nonneg (hn t (Ioo_subset_Icc_self h)).le k)⟩
  exact ⟨decay_bound ht hr hn hg hm hc hderiv, decay_time ht hr hn hg hm hc hderiv⟩

/-- With a nonnegative rotation integral, each positive initial radius gives
a positive lower bound at every later time on the segment. -/
theorem polar_growth
    (hP : ∀ r x y : ℝ, P (r * x) (r * y) = r ^ (k + 1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r * x) (r * y) = r ^ (k + 1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : ℝ × ℝ => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : ℝ × ℝ => Q z.1 z.2))
    (hne : ∀ θ, angular P Q θ ≠ 0) (hi : 0 ≤ turnIntegral P Q) :
    ∃ M : ℝ, ∀ (x y : ℝ → ℝ) (T : ℝ), 0 < T → Solves P Q x y T →
      (∀ t ∈ Icc 0 T, 0 < radius (x t) (y t)) →
      Real.exp (-M) * radius (x 0) (y 0) ≤ radius (x T) (y T) := by
  obtain ⟨F, f, M, c, dF, hM, heq, hsign⟩ := rotation_potential
    (continuous_radial hp.continuous hq.continuous) (continuous_angular hp.continuous hq.continuous)
    (periodic_radial P Q) (periodic_angular P Q) hne
  have hc : 0 ≤ c := le_of_not_gt fun h => (not_lt_of_ge hi) (hsign.mp h)
  refine ⟨M + M, ?_⟩
  intro x y T ht sol hn
  let r (t : ℝ) := radius (x t) (y t)
  have hr : ContinuousOn r (Icc 0 T) :=
    continuous_radius.comp_continuousOn (sol.1.prodMk sol.2.1)
  obtain ⟨θ, hθ, _, hd⟩ := polar_lift hP hQ hp.continuous hq.continuous ht sol hn
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun u => (dF u).continuousAt
  have hg : ContinuousOn (fun t => F (θ t)) (Icc 0 T) := hF.comp_continuousOn hθ
  refine growth_bound ht hr hn hg (potential_difference hM (θ T) (θ 0)) ?_
  intro t h
  obtain ⟨dθ, dr⟩ := hd t h
  refine ⟨_, corrected_rate (r := r) dF dθ dr, ?_⟩
  rw [heq]
  exact mul_nonneg (pow_nonneg (hn t (Ioo_subset_Icc_self h)).le k) hc

end PlanarHgas
