import PlanarHgas.Flow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Expanding rays and Lyapunov instability for homogeneous planar fields. -/

namespace PlanarHgas
open Filter Topology

/-- Running the scalar equation backwards from radius one yields a positive
solution that tends to zero. This avoids any assumption of forward completeness. -/
private theorem backwardRadius (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ → ℝ, r 0 = 1 ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 ≤ t → 0 < r t ∧ HasDerivAt r (-c * r t ^ (k + 1)) t := by
  by_cases hk : k = 0
  · subst k
    refine ⟨fun t => Real.exp (-(c * t)), by simp, ?_, ?_⟩
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    · intro t _
      refine ⟨Real.exp_pos _, ?_⟩
      convert! (((hasDerivAt_id' t).const_mul c).neg.exp) using 1
      simp only [Pi.neg_apply]
      ring
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  let z : ℝ → ℝ := fun t => 1 + ((k : ℝ) * c) * t
  let p := -(k : ℝ)⁻¹
  refine ⟨fun t => z t ^ p, by simp [z], ?_, ?_⟩
  · have hz : Tendsto z atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (mul_pos hk' hc))
    exact (tendsto_rpow_neg_atTop (inv_pos.mpr hk')).comp hz
  · intro t ht
    have hp : 0 < z t := by unfold z; positivity
    refine ⟨Real.rpow_pos_of_pos hp _, ?_⟩
    have dz : HasDerivAt z ((k : ℝ) * c) t := by
      simpa [z] using (((hasDerivAt_id' t).const_mul ((k : ℝ) * c)).const_add 1)
    have hpow : (z t ^ p) ^ (k + 1) = z t ^ (p - 1) := by
      rw [← Real.rpow_mul_natCast hp.le, Nat.cast_add, Nat.cast_one]
      congr 1
      dsimp [p]
      field_simp
      ring
    rw [hpow, show -c = (k : ℝ) * c * p by dsimp [p]; field_simp]
    exact dz.rpow_const (Or.inl hp.ne')

/-- A positive radial coefficient on any nonzero invariant ray excludes stability. -/
theorem not_stable_of_ray {P Q : ℝ → ℝ → ℝ} (k : ℕ) {a b c : ℝ}
    (hc : 0 < c) (hne : a ≠ 0 ∨ b ≠ 0)
    (hP : ∀ s : ℝ, 0 < s → P (s * a) (s * b) = c * s ^ (k + 1) * a)
    (hQ : ∀ s : ℝ, 0 < s → Q (s * a) (s * b) = c * s ^ (k + 1) * b) :
    ¬ Stable P Q := by
  intro stable
  have he : 0 < max |a| |b| := lt_max_iff.mpr (hne.imp abs_pos.mpr abs_pos.mpr)
  obtain ⟨δ, hδ, bound⟩ := stable _ he
  obtain ⟨r, hr, hlim, hdr⟩ := backwardRadius k hc
  have small (z : ℝ) : ∀ᶠ T in atTop, |r T * z| < δ := by
    have hz : Tendsto (fun T => |r T * z|) atTop (𝓝 0) := by
      simpa using (hlim.mul_const z).abs
    exact hz.eventually (gt_mem_nhds hδ)
  obtain ⟨T, hT, ha, hb⟩ := ((eventually_gt_atTop 0).and ((small a).and (small b))).exists
  let s : ℝ → ℝ := fun t => r (T - t)
  have ds (t : ℝ) (ht : t ≤ T) : HasDerivAt s (c * s t ^ (k + 1)) t := by
    have du := (hasDerivAt_id' t).const_sub T
    simpa [s, Function.comp_def] using (hdr (T-t) (sub_nonneg.mpr ht)).2.comp t du
  have hcont : ContinuousOn s (Set.Icc 0 T) :=
    fun t ht => (ds t ht.2).continuousAt.continuousWithinAt
  have sol : Solves P Q (fun t => s t * a) (fun t => s t * b) T := by
    refine ⟨hcont.mul continuousOn_const, hcont.mul continuousOn_const, ?_⟩
    intro t ht
    have hpos : 0 < s t := (hdr (T-t) (sub_nonneg.mpr ht.2.le)).1
    rw [hP _ hpos, hQ _ hpos]
    exact ⟨(ds t ht.2.le).mul_const a, (ds t ht.2.le).mul_const b⟩
  have fin := bound _ _ _ hT sol (by simpa [s] using ha) (by simpa [s] using hb)
  simp only [s, sub_self, hr, one_mul] at fin
  exact lt_irrefl _ (max_lt fin.1 fin.2)

/-- Instability branch of the fixed-degree reduction in Theorem 9.3. -/
theorem unstable_of_neg (k : ℕ) {u v : ℝ} (h : v - u ^ 2 < 0) :
    ¬ Stable (first k u v) (second k u) := by
  have hp : 0 < u ^ 2 - v := by linarith
  let c := Real.sqrt (u ^ 2 - v)
  have hc : 0 < c := Real.sqrt_pos.mpr hp
  have hc2 : c ^ 2 = u ^ 2 - v := Real.sq_sqrt hp.le
  apply not_stable_of_ray k (a := u + c) (b := 1) hc (Or.inr one_ne_zero)
  · intro s _
    unfold first
    rw [mul_one, pow_succ, show v = u ^ 2 - c ^ 2 by linarith]
    ring
  · intro s _
    unfold second
    rw [mul_one, pow_succ]
    ring

end PlanarHgas
