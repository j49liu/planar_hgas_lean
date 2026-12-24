import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Homogeneous planar polynomial components in dense coefficient form. -/

namespace PlanarHgas

/-- The coefficient at index i multiplies x^(d−i) y^i. -/
noncomputable def dense (d : ℕ) (a : Fin (d + 1) → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, a i * x ^ (d - i.val) * y ^ i.val

theorem dense_homogeneous (d : ℕ) (a : Fin (d + 1) → ℝ) (r x y : ℝ) :
    dense d a (r * x) (r * y) = r ^ d * dense d a x y := by
  unfold dense
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, mul_pow]
  calc
    _ = (r ^ (d - i.val) * r ^ i.val) * (a i * x ^ (d - i.val) * y ^ i.val) := by ac_rfl
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]

theorem dense_smooth (d : ℕ) (a : Fin (d + 1) → ℝ) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => dense d a z.1 z.2) := by
  unfold dense
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul (contDiff_fst.pow (d - i.val))).mul (contDiff_snd.pow i.val)

end PlanarHgas
