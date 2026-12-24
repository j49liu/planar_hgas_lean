import PlanarHgas.Criterion

/-! Positive dilations of maximal trajectories, including the case of
finite escape time. Local attraction entails forward completeness for
all initial conditions. -/
namespace PlanarHgas
open Set Filter Topology

variable {V : Plane → Plane} {k : ℕ} {r T : ℝ} {p : Plane}

def Scales (V : Plane → Plane) (k : ℕ) :=
  ∀ r : ℝ, 0 < r → ∀ x : Plane, V (r • x) = r^(k+1) • V x

theorem Segment.rescale {z : ℝ → Plane} (h : Segment V z (r^k*T))
    (hv : Scales V k) (hr : 0 < r) : Segment V (fun t => r • z (r^k*t)) T := by
  have hpow := pow_pos hr k
  constructor
  · refine continuousOn_const.smul (h.1.comp (continuousOn_const.mul continuousOn_id) ?_)
    exact fun t ht => ⟨mul_nonneg hpow.le ht.1,mul_le_mul_of_nonneg_left ht.2 hpow.le⟩
  intro t ht
  have hd := h.2 (r^k*t) ⟨mul_pos hpow ht.1,mul_lt_mul_of_pos_left ht.2 hpow⟩
  simpa [Function.comp_def,smul_smul,hv r hr,pow_succ'] using
    (hd.scomp t ((hasDerivAt_id' t).const_mul (r^k))).const_smul r

theorem Scales.lifetime (hv : Scales V k) (hr : 0 < r)
    (h : r^k*T ∈ lifetime V p) : T ∈ lifetime V (r • p) := by
  obtain ⟨ht,z,hz,h⟩ := h
  refine ⟨nonneg_of_mul_nonneg_right ht (pow_pos hr k),_,?_,h.rescale hv hr⟩
  simp [hz]


theorem scaled_lifetime (hv : Scales V k) (hr : 0 < r) :
    T ∈ lifetime V (r • p) ↔ r^k*T ∈ lifetime V p := by
  refine ⟨fun h => ?_,hv.lifetime hr⟩
  have hh : r⁻¹^k*(r^k*T) ∈ lifetime V (r • p) := by
    rwa [inv_pow,inv_mul_cancel_left₀ (pow_pos hr k).ne']
  simpa [inv_smul_smul₀ hr.ne'] using hv.lifetime (inv_pos.mpr hr) hh

theorem scaled_trajectory (hd : ContDiff ℝ 1 V) (hv : Scales V k) (hr : 0 < r)
    (ht : r^k*T ∈ lifetime V p) :
    trajectory V (r • p) T = r • trajectory V p (r^k*T) := by
  have hz := (trajectory_segment hd ht).rescale hv hr
  apply hz.eq_trajectory hd (by simp [trajectory_zero hd])
  exact right_mem_Icc.mpr (hv.lifetime hr ht).1

def AttractsFrom (V : Plane → Plane) (p : Plane) :=
  (∀ t : ℝ, 0 ≤ t → t ∈ lifetime V p) ∧ Tendsto (trajectory V p) atTop (𝓝 0)

theorem AttractsFrom.rescale (h : AttractsFrom V p)
    (hd : ContDiff ℝ 1 V) (hv : Scales V k) (hr : 0 < r) :
    AttractsFrom V (r • p) := by
  have ht (t : ℝ) (ht : 0 ≤ t) := h.1 (r^k*t) (mul_nonneg (pow_pos hr k).le ht)
  refine ⟨fun t h => hv.lifetime hr (ht t h),?_⟩
  have lim := h.2.comp (tendsto_id.const_mul_atTop (pow_pos hr k))
  have lim' := (tendsto_const_nhds (x := r)).smul lim
  rw [smul_zero] at lim'
  apply lim'.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  exact (scaled_trajectory hd hv hr (ht t ht')).symm

theorem local_iff_global_attraction (hd : ContDiff ℝ 1 V) (hv : Scales V k) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ p, ‖p‖ < δ → AttractsFrom V p) ↔ ∀ p, AttractsFrom V p := by
  refine ⟨?_, fun h => ⟨1,one_pos,fun p _ => h p⟩⟩
  rintro ⟨δ,hδ,h⟩ p
  let s := δ / (‖p‖+1)
  have hs : 0 < s := by unfold s; positivity
  have hp : ‖s • p‖ < δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    have he : s * (‖p‖+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  simpa [inv_smul_smul₀ hs.ne'] using (h _ hp).rescale hd hv (inv_pos.mpr hs)

end PlanarHgas
