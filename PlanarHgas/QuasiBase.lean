import PlanarHgas.QuasiIntegral
import PlanarHgas.Criterion

/-! Weighted radius and angular and radial equations in physical time. -/
namespace PlanarHgas.Quasi
open Set

noncomputable def gauge (p q : ℕ) (z : Plane) : ℝ :=
  (z.1 ^ (2*q) + z.2 ^ (2*p)) ^ (1 / (2 * p * q : ℝ))

noncomputable def rad (p q : ℕ) (P Q : Component) (u v : ℝ → ℝ) (t : ℝ) :=
  N p q P Q (u t) (v t) / (p * q : ℝ)

noncomputable def ang (p q : ℕ) (P Q : Component) (u v : ℝ → ℝ) (t : ℝ) :=
  K p q P Q (u t) (v t) / (2 * p * q : ℝ)

def Lift (p q δ : ℕ) (P Q : Component) (u v : ℝ → ℝ) : Prop :=
  ∀ (z : ℝ → Plane) (S : ℝ), 0 < S → Segment (field P Q) z S →
    (∀ t ∈ Icc 0 S, 0 < gauge p q (z t)) →
    let r (t : ℝ) := gauge p q (z t)
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 S) ∧
      (∀ t ∈ Icc 0 S, (z t).1 = r t ^ p * u (θ t) ∧ (z t).2 = r t ^ q * v (θ t)) ∧
      ∀ t ∈ Ioo 0 S, HasDerivAt θ (r t ^ δ * ang p q P Q u v (θ t)) t ∧
        HasDerivAt (fun s => Real.log (r s)) (r t ^ δ * rad p q P Q u v (θ t)) t

def GaugeDecay (p q δ : ℕ) (V : Plane → Plane) : Prop :=
  ∃ M c : ℝ, c < 0 ∧ ∀ (z : ℝ → Plane) (T : ℝ), 0 < T → Segment V z T →
    (∀ t ∈ Icc 0 T, 0 < gauge p q (z t)) →
    gauge p q (z T) ≤ Real.exp M * gauge p q (z 0) ∧
    ∀ b : ℝ, 0 < b → (∀ t ∈ Icc 0 T, b ≤ gauge p q (z t)) →
      Real.log (gauge p q (z T)) ≤ Real.log (gauge p q (z 0)) + M + b ^ δ * c * T

end PlanarHgas.Quasi
