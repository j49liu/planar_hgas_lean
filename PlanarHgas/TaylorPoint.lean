import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Gaussian rational coordinates for complex root subdivision. -/
namespace PlanarHgas.Subdivision

abbrev Point := ℚ × ℚ

noncomputable def embed (c : Point) : ℂ := ⟨c.1,c.2⟩

@[simp] theorem embed_re (c : Point) : (embed c).re = c.1 := rfl

@[simp] theorem embed_im (c : Point) : (embed c).im = c.2 := rfl

theorem embed_eq (c : Point) : embed c = (c.1:ℂ) + (c.2:ℂ) * Complex.I := by
  apply Complex.ext <;> simp

def norm2 (z : Point) := z.1^2 + z.2^2

theorem norm2_eq (c : Point) : (norm2 c : ℝ) = ‖embed c‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,embed_re,embed_im,norm2]
  push_cast
  ring

end PlanarHgas.Subdivision
