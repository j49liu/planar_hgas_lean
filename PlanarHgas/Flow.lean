import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Stability of planar fields via finite trajectory segments. -/

namespace PlanarHgas

/-- A classical solution on the time interval [0,T]. -/
def Solves (P Q : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn x (Set.Icc 0 T) ∧ ContinuousOn y (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt x (P (x t) (y t)) t ∧ HasDerivAt y (Q (x t) (y t)) t

/-- Lyapunov stability at zero in the max norm. The last time of the
segment is arbitrary. No isolation or global existence assumption is made. -/
def Stable (P Q : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (x y : ℝ → ℝ) (T : ℝ), 0 < T → Solves P Q x y T →
      |x 0| < δ → |y 0| < δ → |x T| < ε ∧ |y T| < ε

/-- First component of the field of degree k+1 in Theorem 9.3. -/
def first (k : ℕ) (u v x y : ℝ) := y ^ k * (u * x - v * y)

/-- Second component of the same field. -/
def second (k : ℕ) (u x y : ℝ) := y ^ k * (x - u * y)

end PlanarHgas
