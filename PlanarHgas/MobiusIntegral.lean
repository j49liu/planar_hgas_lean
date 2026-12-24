import PlanarHgas.MobiusGeometry
import PlanarHgas.PoleSums

/-! Root selection by the logarithmic derivative. The change of variable
turns one circuit of the diameter circle into an integral on the line. -/
namespace PlanarHgas
open Complex Polynomial

noncomputable def rootKernel (p : ℂ[X]) (u v t : ℝ) : ℂ :=
  let w := circlePoint u v t
  w * p.derivative.eval w / p.eval w / ((t : ℂ) + I)^2

private theorem pole_contribution {u v : ℝ} {z : ℂ} (hv : (v : ℂ) ≠ z)
    (hz : diskTest u v z ≠ 0) :
    SymmetricIntegral
      (fun t => I * ((v : ℂ) - u) * (circlePoint u v t * (1 / (circlePoint u v t - z)) /
        ((t : ℂ) + I) ^ 2)) (if 0 < diskTest u v z then 2 * Real.pi * I * z else 0) := by
  have hn := normSq_pos.mpr (sub_ne_zero.mpr hv)
  have hne : (circlePole u v z).im ≠ 0 := by
    rw [circlePole_im]
    exact div_ne_zero hz hn.ne'
  have h1 := pole_symmetric (z := -I) (by simp) 1
  have h0 := pole_symmetric (z := -I) (by simp) 0
  have hs := (h1.const_mul (I * ((v : ℂ) - u))).add
    (((pole_symmetric hne 0).sub h0).const_mul z)
  simp only [zero_add, pow_one, if_true, one_ne_zero, if_false] at hs
  refine hs.congr (fun t => (circle_summand hv hne t).symm) ?_
  simp only [circlePole_im, lt_div_iff₀ hn, zero_mul, neg_im, I_im, not_lt.mpr
    (show (-1 : ℝ) ≤ 0 by norm_num), if_false]
  split <;> ring

/-- Each root in the open disk contributes itself. The others contribute zero. -/
theorem disk_integral {p : ℂ[X]} {u v : ℝ} (hp : p ≠ 0)
    (hs : p.Separable) (hv : p.eval (v : ℂ) ≠ 0)
    (h : ∀ z ∈ p.roots, diskTest u v z ≠ 0) :
    (∀ t, p.eval (circlePoint u v t) ≠ 0) ∧
    SymmetricIntegral (fun t => I * ((v : ℂ) - u) * rootKernel p u v t)
      (2 * Real.pi * I * ∑ z ∈ p.roots.toFinset with 0 < diskTest u v z, z) := by
  classical
  have hve (z) (hz : z ∈ p.roots) : (v : ℂ) ≠ z := by
    rintro rfl
    exact hv ((mem_roots hp).mp hz)
  have hne (t : ℝ) : p.eval (circlePoint u v t) ≠ 0 := by
    intro he
    have hm := (mem_roots hp).mpr he
    have hv' := hve _ hm
    apply circlePoint_ne hv' _ t rfl
    rw [circlePole_im]
    exact div_ne_zero (h _ hm) (normSq_pos.mpr (sub_ne_zero.mpr hv')).ne'
  refine ⟨hne, ?_⟩
  have H := SymmetricIntegral.sum (s := p.roots.toFinset)
    (fun z hz => pole_contribution (hve z (Multiset.mem_toFinset.mp hz))
      (h z (Multiset.mem_toFinset.mp hz)))
  refine H.congr ?_ ?_
  · intro t
    unfold rootKernel
    dsimp only
    rw [mul_div_assoc, (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero (hne t)]
    rw [← Multiset.toFinset_eq (nodup_roots hs)]
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_eq_multiset_sum]
  · rw [← Finset.sum_filter, Finset.mul_sum]

/-- With one selected root the real part of the kernel has integral
π times that root divided by the radius of the disk. -/
theorem root_integral {p : ℂ[X]} {u v x : ℝ} (hp : p ≠ 0) (hs : p.Separable)
    (hv : p.eval (v : ℂ) ≠ 0) (hx : p.eval (x : ℂ) = 0)
    (hu : u < x) (hxv : x < v)
    (h : ∀ z ∈ p.roots, z ≠ (x : ℂ) → diskTest u v z < 0) :
    (∀ t, p.eval (circlePoint u v t) ≠ 0) ∧
      SymmetricIntegral (rootKernel p u v) (↑(Real.pi * (2 * x / (v-u))) : ℂ) := by
  classical
  have hpos : 0 < diskTest u v (x : ℂ) := by
    simpa [diskTest] using mul_pos (sub_pos.mpr hu) (sub_pos.mpr hxv)
  have hne (z) (hz : z ∈ p.roots) : diskTest u v z ≠ 0 := by
    by_cases he : z = (x : ℂ)
    · exact he.symm ▸ hpos.ne'
    exact (h z hz he).ne
  obtain ⟨hn, hi⟩ := disk_integral hp hs hv hne
  have hset : p.roots.toFinset.filter (fun z => 0 < diskTest u v z) = {(x : ℂ)} := by
    ext z
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
    constructor
    · exact fun hh => by_contra fun he => (h z hh.1 he).not_gt hh.2
    · rintro rfl
      exact ⟨(mem_roots hp).mpr hx, hpos⟩
  rw [hset, Finset.sum_singleton] at hi
  have hvu : (v : ℂ) - u ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne (hu.trans hxv).ne')
  have hc := mul_ne_zero I_ne_zero hvu
  refine ⟨hn, (hi.const_mul (I * ((v : ℂ) - u))⁻¹).congr ?_ ?_⟩
  · exact fun _ => inv_mul_cancel_left₀ hc _
  · push_cast
    field_simp

end PlanarHgas
