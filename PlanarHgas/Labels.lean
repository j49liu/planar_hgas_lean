import PlanarHgas.IsolatingDisk
import PlanarHgas.IntegralSum

/-! The isolating-interval input representation of Section 7. -/
namespace PlanarHgas
open Polynomial Set

structure RootLabel where
  poly : ℤ[X]
  left : ℚ
  right : ℚ

/-- The interval contains exactly the specified root. The two endpoints
are checked in the real embedding of the integer polynomial. -/
def RootLabel.represents (l : RootLabel) (x : ℝ) : Prop :=
  let p := l.poly.map (algebraMap ℤ ℝ)
  x ∈ Ioo (l.left : ℝ) l.right ∧ p.eval (l.left : ℝ) ≠ 0 ∧ p.eval (l.right : ℝ) ≠ 0 ∧
    p.eval x = 0 ∧ ∀ y ∈ Ioo (l.left : ℝ) l.right, p.eval y = 0 → y = x

theorem RootLabel.unique {l : RootLabel} {x y : ℝ}
    (hx : l.represents x) (hy : l.represents y) : x = y :=
  hy.2.2.2.2 x hx.1 hx.2.2.2.1

theorem RootLabel.algebraic {l : RootLabel} {x : ℝ} (h : l.represents x) : IsAlgebraic ℚ x := by
  apply IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  refine ⟨l.poly, fun e => h.2.1 (by simp [e]), ?_⟩
  rw [← eval_map_algebraMap]
  exact h.2.2.2.1

/-- Every real algebraic number admits an integer polynomial and a
rational isolating interval. The statement is existential. -/
theorem exists_label {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ l : RootLabel, l.represents x := by
  obtain ⟨p,hp,_,he⟩ := algebraic_polynomial hx
  obtain ⟨u,v,hu,hv,hu',hv',hd⟩ := isolating_disk hp he
  obtain ⟨q,n,hn,_,hq⟩ := clear_positive p
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn.ne'
  have eval (a : ℚ) (h : p.eval a ≠ 0) :
      (p.map (algebraMap ℚ ℝ)).eval (a : ℝ) ≠ 0 := by
    rw [eval_map]
    change p.eval₂ (algebraMap ℚ ℝ) (algebraMap ℚ ℝ a) ≠ 0
    rw [eval₂_at_apply]
    exact (_root_.map_ne_zero (algebraMap ℚ ℝ)).mpr h
  have root (y : ℝ) : (q.map (algebraMap ℤ ℝ)).eval y = 0 ↔
      (p.map (algebraMap ℚ ℂ)).eval (y : ℂ) = 0 := by
    rw [hq, eval_mul, eval_C, mul_eq_zero, or_iff_right hn', eval_map_algebraMap,
      eval_map_algebraMap]
    change _ ↔ aeval (algebraMap ℝ ℂ y) p = 0
    rw [aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
  refine ⟨⟨q,u,v⟩, ⟨hu,hv⟩, ?_, ?_, (root x).mpr he, ?_⟩
  · simpa only [hq, eval_mul, eval_C] using mul_ne_zero hn' (eval u hu')
  · simpa only [hq, eval_mul, eval_C] using mul_ne_zero hn' (eval v hv')
  intro y hy hy0
  by_contra hne
  have hm := (mem_roots (Polynomial.map_ne_zero (f := algebraMap ℚ ℂ) hp)).mpr
    ((root y).mp hy0)
  have hpos : 0 < diskTest u v (y : ℂ) := by
    simpa only [diskTest, Complex.ofReal_re, Complex.ofReal_im, zero_pow (by decide : 2 ≠ 0),
      sub_zero] using mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  exact (hd _ hm (Complex.ofReal_injective.ne hne)).not_gt hpos

end PlanarHgas
