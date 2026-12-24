import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Rational projections for recovering the minimal polynomial of a
labelled real algebraic number. All indices are finite and explicit. -/
namespace PlanarHgas.Lattice
abbrev Vec (m : ℕ) := Fin m → ℚ
variable {m : ℕ}

def dot (x y : Vec m) : ℚ := ∑ i, x i * y i
def sqLen (x : Vec m) := dot x x
def mu (x y : Vec m) := dot x y / sqLen x
def proj (x y : Vec m) := y - mu x y • x
def gram : List (Vec m) → ℚ
  | [] => 1
  | x :: xs => sqLen x * gram (xs.map (proj x))
termination_by xs => xs.length
decreasing_by simp

def Integral (x : Vec m) : Prop := ∀ i, ∃ z : ℤ, x i = (z:ℚ)

theorem dot_comm (x y : Vec m) : dot x y = dot y x := by simp [dot,mul_comm]

@[simp] theorem dot_add (x y z : Vec m) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]

@[simp] theorem dot_sub (x y z : Vec m) : dot x (y-z) = dot x y - dot x z := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

@[simp] theorem dot_smul (x : Vec m) (r : ℚ) (y : Vec m) : dot x (r • y) = r * dot x y := by
  simp [dot,Finset.mul_sum,mul_left_comm]

@[simp] theorem sub_dot (x y z : Vec m) : dot (x-y) z = dot x z - dot y z := by
  rw [dot_comm,dot_sub,dot_comm z x,dot_comm z y]

@[simp] theorem smul_dot (r : ℚ) (x y : Vec m) : dot (r • x) y = r * dot x y := by
  rw [dot_comm,dot_smul,dot_comm]

theorem sqLen_nonneg (x : Vec m) : 0 ≤ sqLen x :=
  Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_self_nonneg (x i))

@[simp] theorem sqLen_eq_zero {x : Vec m} : sqLen x = 0 ↔ x = 0 := by
  rw [sqLen,dot,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)]
  simp [funext_iff]

theorem dot_proj (x y : Vec m) : dot x (proj x y) = 0 := by
  by_cases hx : x = 0
  · simp [hx,dot]
  have hs := mt sqLen_eq_zero.mp hx
  rw [proj,dot_sub,dot_smul,← sqLen,mu,div_mul_cancel₀ _ hs,sub_self]

theorem proj_sq (x y : Vec m) : sqLen (proj x y) = sqLen y - mu x y ^ 2 * sqLen x := by
  change dot (y - mu x y • x) (proj x y) = _
  rw [sub_dot,smul_dot,dot_proj,mul_zero,sub_zero,proj,dot_sub,dot_smul,dot_comm y x]
  by_cases hx : x = 0
  · simp [hx,sqLen,dot]
  have hs := mt sqLen_eq_zero.mp hx
  rw [← sqLen,mu]
  field_simp

theorem proj_le (x y : Vec m) : sqLen (proj x y) ≤ sqLen y := by
  rw [proj_sq]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sqLen_nonneg _))

theorem gram_nonneg (xs : List (Vec m)) : 0 ≤ gram xs := by
  induction xs using gram.induct with
  | case1 => rw [gram]; exact zero_le_one
  | case2 x xs ih => rw [gram]; exact mul_nonneg (sqLen_nonneg x) (by simpa using ih)

end PlanarHgas.Lattice
