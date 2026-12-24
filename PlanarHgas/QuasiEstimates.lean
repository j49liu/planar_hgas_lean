import PlanarHgas.QuasiBase

/-! The radius estimates use the actual period of the auxiliary solution.
All inequalities refer to physical time. -/
namespace PlanarHgas.Quasi
open Set Filter Topology

variable {p q δ : ℕ} {P Q : Component} {u v : ℝ → ℝ} {L : ℝ}

def AngularTest (p q : ℕ) (P Q : Component) (u v : ℝ → ℝ) (L : ℝ) : Prop :=
  ((∃ t, ang p q P Q u v t = 0) ∧
    ∀ t, ang p q P Q u v t = 0 → rad p q P Q u v t < 0) ∨
  ((∀ t, ang p q P Q u v t ≠ 0) ∧ turn p q P Q u v L < 0)

theorem decay_of_lift (gc : Continuous (gauge p q))
    (lift : Lift p q δ P Q u v) (hL : 0 < L)
    (hR : Continuous (rad p q P Q u v)) (hΩ : ContDiff ℝ 1 (ang p q P Q u v))
    (pR : Function.Periodic (rad p q P Q u v) L) (pΩ : Function.Periodic (ang p q P Q u v) L)
    (good : AngularTest p q P Q u v L) : GaugeDecay p q δ (field P Q) := by
  let R := rad p q P Q u v
  let Ω := ang p q P Q u v
  have pot : ∃ (F f : ℝ → ℝ) (M c : ℝ), (∀ θ, HasDerivAt F (f θ) θ) ∧ c < 0 ∧
      (∀ θ, R θ - Ω θ * f θ ≤ c) ∧
      ∀ (a θ : ℝ → ℝ) (T : ℝ), 0 < T → ContinuousOn a (Icc 0 T) →
        ContinuousOn θ (Icc 0 T) →
        (∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * Ω (θ t)) t) →
        |F (θ T) - F (θ 0)| ≤ M := by
    rcases good with ⟨hz,hneg⟩ | ⟨hne,hi⟩
    · exact ray_potential_period hL hR hΩ pR pΩ hz hneg
    · obtain ⟨F,f,M,c,dF,hM,heq,hsign⟩ :=
        rotation_potential_period hL hR hΩ.continuous pR pΩ hne
      exact ⟨F,f,M+M,c,dF,hsign.mpr hi,fun θ => (heq θ).le,
        fun _ θ T _ _ _ _ => potential_difference hM (θ T) (θ 0)⟩
  obtain ⟨F,f,M,c,dF,hc,hrate,hchange⟩ := pot
  refine ⟨M,c,hc,?_⟩
  intro z T ht sol hn
  let r (t : ℝ) := gauge p q (z t)
  have hr : ContinuousOn r (Icc 0 T) := gc.comp_continuousOn sol.1
  obtain ⟨θ,hθ,_,hd⟩ := lift z T ht sol hn
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun u => (dF u).continuousAt
  have hg : ContinuousOn (fun t => F (θ t)) (Icc 0 T) := hF.comp_continuousOn hθ
  have hm := hchange (fun t => r t ^ δ) θ T ht (hr.pow δ) hθ (fun t h => (hd t h).1)
  have hderiv (t) (h : t ∈ Ioo 0 T) : ∃ w : ℝ,
      HasDerivAt (fun s => Real.log (r s) - F (θ s)) w t ∧ w ≤ r t ^ δ * c := by
    obtain ⟨dθ,dr⟩ := hd t h
    exact ⟨_, corrected_rate (r := r) dF dθ dr,
      mul_le_mul_of_nonneg_left (hrate (θ t)) (pow_nonneg (hn t (Ioo_subset_Icc_self h)).le δ)⟩
  exact ⟨decay_bound ht hr hn hg hm hc hderiv, decay_time ht hr hn hg hm hc hderiv⟩

theorem growth_of_lift (gc : Continuous (gauge p q))
    (lift : Lift p q δ P Q u v) (hL : 0 < L)
    (hR : Continuous (rad p q P Q u v)) (hΩ : Continuous (ang p q P Q u v))
    (pR : Function.Periodic (rad p q P Q u v) L) (pΩ : Function.Periodic (ang p q P Q u v) L)
    (hne : ∀ t, ang p q P Q u v t ≠ 0) (hi : 0 ≤ turn p q P Q u v L) :
    ∃ M : ℝ, ∀ (z : ℝ → Plane) (T : ℝ), 0 < T → Segment (field P Q) z T →
      (∀ t ∈ Icc 0 T, 0 < gauge p q (z t)) →
      Real.exp (-M) * gauge p q (z 0) ≤ gauge p q (z T) := by
  obtain ⟨F,f,M,c,dF,hM,heq,hsign⟩ := rotation_potential_period hL hR hΩ pR pΩ hne
  have hc : 0 ≤ c := le_of_not_gt fun h => (not_lt_of_ge hi) (hsign.mp h)
  refine ⟨M+M,?_⟩
  intro z T ht sol hn
  let r (t : ℝ) := gauge p q (z t)
  have hr : ContinuousOn r (Icc 0 T) := gc.comp_continuousOn sol.1
  obtain ⟨θ,hθ,_,hd⟩ := lift z T ht sol hn
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun u => (dF u).continuousAt
  have hg : ContinuousOn (fun t => F (θ t)) (Icc 0 T) := hF.comp_continuousOn hθ
  refine growth_bound ht hr hn hg (potential_difference hM (θ T) (θ 0)) ?_
  intro t h
  obtain ⟨dθ,dr⟩ := hd t h
  refine ⟨_, corrected_rate (r := r) dF dθ dr, ?_⟩
  rw [heq]
  exact mul_nonneg (pow_nonneg (hn t (Ioo_subset_Icc_self h)).le δ) hc

end PlanarHgas.Quasi
