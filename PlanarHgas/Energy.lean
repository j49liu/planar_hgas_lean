import PlanarHgas.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! A conserved quadratic form for the stable branch of Theorem 9.3. -/

namespace PlanarHgas

private def energy (u v x y : ℝ) : ℝ :=
  (x - u * y) ^ 2 + (v - u ^ 2) * y ^ 2

private theorem energy_conserved {k : ℕ} {u v T : ℝ} {x y : ℝ → ℝ}
    (hT : 0 < T) (sol : Solves (first k u v) (second k u) x y T) :
    energy u v (x T) (y T) = energy u v (x 0) (y 0) := by
  obtain ⟨hx, hy, hderiv⟩ := sol
  let E (t : ℝ) := energy u v (x t) (y t)
  have hc : ContinuousOn E (Set.Icc 0 T) := by
    unfold E energy
    fun_prop
  have hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt E 0 t := by
    intro t ht
    obtain ⟨dx, dy⟩ := hderiv t ht
    have dz := dx.sub (dy.const_mul u)
    convert! (dz.pow 2).add ((dy.pow 2).const_mul (v - u ^ 2)) using 1
    simp only [Pi.sub_apply, first, second, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hT hc hd
  exact sub_eq_zero.mp (by simpa using (div_eq_iff (sub_ne_zero.mpr hT.ne')).mp hslope.symm)

-- Completing two squares bounds both coordinates without dividing by v.
private theorem energy_bound (u v x y : ℝ) :
    (v - u ^ 2) * (x ^ 2 + y ^ 2) ≤ (1 + v) * energy u v x y := by
  calc
    _ ≤ (v - u ^ 2) * (x ^ 2 + y ^ 2) + ((x - u * y) ^ 2 + (u * x - v * y) ^ 2) :=
      le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by unfold energy; ring

/-- A positive determinant makes the origin Lyapunov stable at every degree. -/
theorem stable_of_pos (k : ℕ) {u v : ℝ} (h : 0 < v - u ^ 2) :
    Stable (first k u v) (second k u) := by
  intro ε hε
  let E (p : ℝ × ℝ) := (1 + v) * energy u v p.1 p.2
  have hc : ContinuousAt E (0, 0) := by
    unfold E energy
    fun_prop
  have hzero : E (0, 0) = 0 := by simp [E, energy]
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc
    ((v - u ^ 2) * ε ^ 2) (mul_pos h (sq_pos_of_pos hε))
  refine ⟨δ, hδ, ?_⟩
  intro x y T hT sol hx hy
  have hd : dist (x 0, y 0) ((0, 0) : ℝ × ℝ) < δ := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using And.intro hx hy
  have hsmall := hnear hd
  rw [Real.dist_eq, hzero, sub_zero] at hsmall
  have hfinal : (1 + v) * energy u v (x T) (y T) < (v - u ^ 2) * ε ^ 2 := by
    rw [energy_conserved hT sol]
    exact (le_abs_self _).trans_lt hsmall
  have hs : x T ^ 2 + y T ^ 2 < ε ^ 2 :=
    (mul_lt_mul_iff_right₀ h).mp ((energy_bound u v (x T) (y T)).trans_lt hfinal)
  exact ⟨abs_lt_of_sq_lt_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hs) hε.le,
    abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hs) hε.le⟩

end PlanarHgas
