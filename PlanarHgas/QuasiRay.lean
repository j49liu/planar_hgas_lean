import PlanarHgas.QuasiEstimates

/-! Necessity of strict radial decay at every stationary angle. -/
namespace PlanarHgas.Quasi
open Set Filter Topology
open scoped NNReal

theorem angle_fixed_from_start {Ω a θ : ℝ → ℝ} {T : ℝ}
    (hΩ : ContDiff ℝ 1 Ω) (ha : ContinuousOn a (Icc 0 T)) (hθ : ContinuousOn θ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt θ (a t * Ω (θ t)) t)
    (ht₀ : 0 < T) (hz : Ω (θ 0) = 0) :
    EqOn θ (fun _ => θ 0) (Icc 0 T) := by
  let s := θ '' Icc 0 T
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hθ) hΩ.locallyLipschitz.locallyLipschitzOn
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hmem (t : ℝ) (ht : t ∈ Ico 0 T) : θ t ∈ s :=
    mem_image_of_mem θ (Ico_subset_Icc_self ht)
  have hv (t : ℝ) (ht : t ∈ Ico 0 T) :
      LipschitzOnWith (A.toNNReal * L) (fun x => a t * Ω x) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hAt : ‖a t‖ ≤ (A.toNNReal : ℝ) :=
      (hA t (Ico_subset_Icc_self ht)).trans (Real.le_coe_toNNReal A)
    rw [dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul hAt (by simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy)
      (norm_nonneg _) (by positivity)
  have hd' (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt θ (a t * Ω (θ t)) (Ici t) t := by
    have hs := Ioo_mem_nhdsGT_of_mem ht
    have ht' := Ico_subset_Icc_self ht
    have hle : 𝓝[>] t ≤ 𝓝[Icc 0 T] t :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hs Ioo_subset_Icc_self))
    have hc := ha.mul (hΩ.continuous.comp_continuousOn hθ)
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      ((hθ t ht').mono Ioo_subset_Icc_self) hs
    apply ((hc t ht').tendsto.mono_left hle).congr'
    exact mem_of_superset hs fun w hw => (hd w hw).deriv.symm
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t x => a t * Ω x)
    (s := fun _ => s) hv hθ hd' hmem continuousOn_const ?_
    (fun _ _ => hmem 0 ⟨le_rfl,ht₀⟩) rfl
  intro t _
  simpa [hz] using (hasDerivAt_const t (θ 0)).hasDerivWithinAt (s := Ici t)

variable {p q δ : ℕ} {P Q : Component} {u v : ℝ → ℝ} {L : ℝ}

theorem gauge_on_circle {x y : ℝ} (h : OnS p q x y) : gauge p q (x,y) = 1 := by
  unfold gauge
  unfold OnS at h
  simp only [h, Real.one_rpow]

/-- A stationary angle with nonnegative radial rate prevents a trajectory
starting on the weighted circle from entering the open unit ball of the gauge. -/
theorem ray_growth (gc : Continuous (gauge p q)) (lift : Lift p q δ P Q u v)
    (hΩ : ContDiff ℝ 1 (ang p q P Q u v))
    {z : ℝ → Plane} {T : ℝ} (ht : 0 < T) (sol : Segment (field P Q) z T)
    (hn : ∀ t ∈ Icc 0 T, 0 < gauge p q (z t)) {a : ℝ} (h0 : z 0 = (u a,v a))
    (hu : OnS p q (u a) (v a)) (ha : ang p q P Q u v a = 0)
    (hr : 0 ≤ rad p q P Q u v a) : 1 ≤ gauge p q (z T) := by
  let r (t : ℝ) := gauge p q (z t)
  have h1 : r 0 = 1 := by unfold r; rw [h0, gauge_on_circle hu]
  have hrc : ContinuousOn r (Icc 0 T) := gc.comp_continuousOn sol.1
  obtain ⟨θ,hθ,he,hd⟩ := lift z T ht sol hn
  have hxy := he 0 (left_mem_Icc.mpr ht.le)
  change (z 0).1 = r 0 ^ p * u (θ 0) ∧ (z 0).2 = r 0 ^ q * v (θ 0) at hxy
  rw [h0,h1,one_pow,one_pow,one_mul,one_mul] at hxy
  have hx : u a = u (θ 0) := hxy.1
  have hy : v a = v (θ 0) := hxy.2
  unfold ang at ha
  unfold rad at hr
  rw [hx,hy] at ha hr
  have hf := angle_fixed_from_start hΩ (hrc.pow δ) hθ (fun t h => (hd t h).1) ht ha
  suffices h : Real.exp (-0) * r 0 ≤ r T by simpa only [neg_zero,Real.exp_zero,one_mul,h1] using h
  refine growth_bound ht hrc hn (continuousOn_const (c := (0 : ℝ))) (by simp) ?_
  intro t h
  have heq : θ t = θ 0 := hf (Ioo_subset_Icc_self h)
  refine ⟨r t ^ δ * rad p q P Q u v (θ t), by simpa [r] using (hd t h).2, ?_⟩
  rw [heq]
  exact mul_nonneg (pow_nonneg (hn t (Ioo_subset_Icc_self h)).le _) hr

end PlanarHgas.Quasi
