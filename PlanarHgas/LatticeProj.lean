import PlanarHgas.LatticeBasic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Orthogonal projection along a list of rational vectors. -/
namespace PlanarHgas.Lattice

variable {m : ℕ}

@[simp] theorem proj_zero (x : Vec m) : proj x 0 = 0 := by simp [proj,mu,dot]

@[simp] theorem proj_self (x : Vec m) : proj x x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [proj,mu,← sqLen,div_self (mt sqLen_eq_zero.mp hx),one_smul,sub_self]

@[simp] theorem proj_sub (x y z : Vec m) : proj x (y-z) = proj x y - proj x z := by
  simp only [proj,mu,dot_sub,sub_div,sub_smul]
  abel

@[simp] theorem proj_add (x y z : Vec m) : proj x (y+z) = proj x y + proj x z := by
  simp only [proj,mu,dot_add,add_div,add_smul]
  abel

@[simp] theorem proj_smul (x : Vec m) (r : ℚ) (y : Vec m) :
    proj x (r • y) = r • proj x y := by
  simp only [proj,mu,dot_smul,mul_div_assoc,smul_sub,smul_smul]

@[simp] theorem proj_int (x : Vec m) (k : ℤ) (y : Vec m) :
    proj x (k • y) = k • proj x y := by
  rw [← Int.cast_smul_eq_zsmul ℚ,proj_smul,Int.cast_smul_eq_zsmul]

def residual : List (Vec m) → Vec m → Vec m
  | [], v => v
  | x::xs, v => residual (xs.map (proj x)) (proj x v)
termination_by xs _ => xs.length
decreasing_by simp

@[simp] theorem residual_nil (v : Vec m) : residual [] v = v := by rw [residual]

theorem residual_cons (x : Vec m) (xs : List (Vec m)) (v : Vec m) :
    residual (x::xs) v = residual (xs.map (proj x)) (proj x v) := by rw [residual]

end PlanarHgas.Lattice
