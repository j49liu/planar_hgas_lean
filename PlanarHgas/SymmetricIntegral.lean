import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic

/-! Integrate partial fractions on finite intervals before taking a limit.
A simple pole alone need not be integrable on the line. -/
namespace PlanarHgas
open Filter Topology MeasureTheory

structure SymmetricIntegral (f : ℝ → ℂ) (L : ℂ) : Prop where
  continuous : Continuous f
  limit : Tendsto (fun R : ℝ => ∫ t in -R..R, f t) atTop (𝓝 L)

namespace SymmetricIntegral

variable {f g : ℝ → ℂ} {L M : ℂ}

theorem congr (h : SymmetricIntegral f L) (he : ∀ t, f t = g t) (hL : L = M) :
    SymmetricIntegral g M := by rwa [← funext he, ← hL]

theorem const_mul (h : SymmetricIntegral f L) (c : ℂ) :
    SymmetricIntegral (fun t => c * f t) (c * L) := by
  refine ⟨continuous_const.mul h.continuous, ?_⟩
  simp_rw [intervalIntegral.integral_const_mul]
  exact tendsto_const_nhds.mul h.limit

theorem add (hf : SymmetricIntegral f L) (hg : SymmetricIntegral g M) :
    SymmetricIntegral (fun t => f t + g t) (L + M) := by
  refine ⟨hf.continuous.add hg.continuous, ?_⟩
  simp_rw [intervalIntegral.integral_add (hf.continuous.intervalIntegrable _ _)
    (hg.continuous.intervalIntegrable _ _)]
  exact hf.limit.add hg.limit

theorem sub (hf : SymmetricIntegral f L) (hg : SymmetricIntegral g M) :
    SymmetricIntegral (fun t => f t - g t) (L - M) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℂ} {A : ι → ℂ}
    (h : ∀ i ∈ s, SymmetricIntegral (F i) (A i)) :
    SymmetricIntegral (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  refine ⟨continuous_finsetSum s (fun i hi => (h i hi).continuous), ?_⟩
  simp_rw [intervalIntegral.integral_finsetSum (f := F)
    (fun i hi => (h i hi).continuous.intervalIntegrable _ _)]
  exact tendsto_finsetSum s fun i hi => (h i hi).limit

theorem ofReal {u : ℝ → ℝ} (hf : Integrable u)
    (h : SymmetricIntegral (fun t => (u t : ℂ)) L) : Complex.ofReal (∫ t, u t) = L := by
  have hl := h.limit
  simp_rw [intervalIntegral.integral_ofReal] at hl
  exact tendsto_nhds_unique
    ((Complex.continuous_ofReal.tendsto _).comp
      (intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id)) hl

theorem realPart (h : SymmetricIntegral f L) (hf : Integrable (fun t => (f t).re)) :
    (∫ t, (f t).re) = L.re := by
  apply tendsto_nhds_unique (intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id)
  refine ((Complex.continuous_re.tendsto L).comp h.limit).congr' ?_
  exact Eventually.of_forall fun R =>
    (Complex.reCLM.intervalIntegral_comp_comm (h.continuous.intervalIntegrable _ _)).symm

end SymmetricIntegral
end PlanarHgas
