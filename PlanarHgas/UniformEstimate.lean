import PlanarHgas.Criterion

/-! Lemma 3.2. An estimate for the auxiliary angular equation implies
both inequalities of the polar criterion. We use the rotation potential
so that no inverse change of the time variable is required. -/
namespace PlanarHgas
open Set

theorem angular_solution {Ω : ℝ → ℝ} (hΩ : ContDiff ℝ 1 Ω)
    (per : Function.Periodic Ω (2 * Real.pi)) :
    ∃ θ : ℝ → ℝ, ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt θ (Ω (θ t)) (Ici 0) t := by
  let V : Plane → Plane := fun p => (Ω p.1,0)
  have hv : ContDiff ℝ 1 V := (hΩ.comp contDiff_fst).prodMk contDiff_const
  let z := trajectory V 0
  have hglobal : lifetime V 0 = Ici 0 := by
    rcases lifetime_dichotomy hv 0 with h | ⟨T,hT,h⟩
    · exact h
    obtain ⟨C,hC⟩ := (per.compact_of_continuous Real.two_pi_pos.ne'
      hΩ.continuous).exists_bound_of_continuousOn continuousOn_id
    have bound (x : ℝ) : ‖Ω x‖ ≤ C := hC _ (mem_range_self x)
    have hc : 0 ≤ C := (norm_nonneg _).trans (bound 0)
    have hb (t : ℝ) (ht : t ∈ lifetime V 0) : ‖z t‖ ≤ C*T := by
      have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt z (V (z s)) (Icc 0 t) s :=
        (trajectory_deriv hv (lifetime_down ht hs)).mono (fun _ hu => lifetime_down ht hu)
      have hn (s : ℝ) (_ : s ∈ Icc 0 t) : ‖V (z s)‖ ≤ C := by
        simpa [V,Prod.norm_def] using bound (z s).1
      have hm := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
        hd hn (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
      have hz : z 0 = 0 := trajectory_zero hv 0
      rw [hz,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (show t ∈ Ico 0 T by rwa [← h]).2.le hc)
    have ht := lifetime_of_bounded hv hb T hT.le
    rw [h] at ht
    exact (lt_irrefl T ht.2).elim
  refine ⟨fun t => (z t).1,fun t ht => ?_⟩
  rw [← hglobal] at ht ⊢
  exact (trajectory_deriv hv ht).fst

def UniformEstimate (R Ω : ℝ → ℝ) :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ θ : ℝ → ℝ,
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt θ (Ω (θ t)) (Ici 0) t) →
    ∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, R (θ t)) ≤ C - c*T


variable {R Ω : ℝ → ℝ}

theorem UniformEstimate.ray (h : UniformEstimate R Ω) {u : ℝ} (hu : Ω u = 0) :
    R u < 0 := by
  obtain ⟨C,c,hC,hc,e⟩ := h
  obtain ⟨T,hT,hT'⟩ : ∃ T : ℝ, 0 < T ∧ C < c*T :=
    ⟨C/c+1, by positivity, by rw [mul_add,mul_div_cancel₀ _ hc.ne']; linarith⟩
  have bound := e (fun _ => u) (fun t _ => by
    rw [hu]; exact (hasDerivAt_const t u).hasDerivWithinAt) T hT.le
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at bound
  by_contra! hr
  linarith [mul_nonneg hT.le hr]

private theorem potential_integral {θ F f : ℝ → ℝ} {b T : ℝ} (ht : 0 ≤ T)
    (hr : Continuous R) (hθ : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt θ (Ω (θ t)) (Ici 0) t)
    (hf : ∀ x, HasDerivAt F (f x) x) (he : ∀ x, R x - Ω x * f x = b) :
    (∫ t in (0:ℝ)..T, R (θ t)) = F (θ T) + b*T - F (θ 0) := by
  let g := fun t => F (θ t) + b*t
  have ct : ContinuousOn θ (Icc 0 T) :=
    fun t h => ((hθ t h.1).mono (fun _ hu => hu.1)).continuousWithinAt
  have cg : ContinuousOn g (Icc 0 T) :=
    ((continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).comp_continuousOn ct).add
      (continuousOn_const.mul continuousOn_id)
  have hd (t : ℝ) (h : t ∈ Ioo 0 T) : HasDerivAt g (R (θ t)) t := by
    have dt := (hθ t h.1.le).hasDerivAt (Ici_mem_nhds h.1)
    convert ((hf (θ t)).comp t dt).add ((hasDerivAt_id' t).const_mul b) using 1
    linarith [he (θ t)]
  have hi : IntervalIntegrable (fun t => R (θ t)) MeasureTheory.volume 0 T :=
    (hr.comp_continuousOn ct).intervalIntegrable_of_Icc ht
  simpa [g] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cg hd hi


theorem UniformEstimate.turn (h : UniformEstimate R Ω) (hr : Continuous R)
    (ho : ContDiff ℝ 1 Ω) (pr : Function.Periodic R (2*Real.pi))
    (po : Function.Periodic Ω (2*Real.pi)) (hne : ∀ θ, Ω θ ≠ 0) :
    (∫ θ in (0:ℝ)..2*Real.pi, R θ / |Ω θ|) < 0 := by
  obtain ⟨F,f,M,b,hf,hm,he,hb⟩ := rotation_potential hr ho.continuous pr po hne
  obtain ⟨θ,hθ⟩ := angular_solution ho po
  obtain ⟨C,c,hC,hc,e⟩ := h
  have hM := (abs_nonneg _).trans (hm 0)
  let T := (C+M+M)/c+1
  have hT : 0 < T := by unfold T; positivity
  have hT' : C+M+M < c*T := by
    unfold T
    rw [mul_add,mul_div_cancel₀ _ hc.ne']
    linarith
  have bound := e θ hθ T hT.le
  rw [potential_integral hT.le hr hθ hf he] at bound
  apply hb.mp
  by_contra! hn
  linarith [(abs_le.mp (hm (θ T))).1,(abs_le.mp (hm (θ 0))).2,mul_nonneg hn hT.le]

theorem gas_of_uniform_estimate {P Q : Component} {k : ℕ}
    (hP : ∀ r x y : ℝ, P (r*x) (r*y) = r^(k+1) * P x y)
    (hQ : ∀ r x y : ℝ, Q (r*x) (r*y) = r^(k+1) * Q x y)
    (hp : ContDiff ℝ 1 (fun z : Plane => P z.1 z.2))
    (hq : ContDiff ℝ 1 (fun z : Plane => Q z.1 z.2))
    (h : UniformEstimate (radial P Q) (angular P Q)) : GAS (field P Q) := by
  apply gas_of_polar_test hP hQ hp hq
  by_cases hz : ∃ θ, angular P Q θ = 0
  · exact Or.inl ⟨hz,fun _ hu => h.ray hu⟩
  push Not at hz
  exact Or.inr ⟨hz,h.turn (continuous_radial hp.continuous hq.continuous)
    (contDiff_angular hp hq) (periodic_radial P Q) (periodic_angular P Q) hz⟩

end PlanarHgas
