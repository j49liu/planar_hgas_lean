import PlanarHgas.BisectLabel
import PlanarHgas.ClearLists
import PlanarHgas.DenseDiv
import PlanarHgas.EmitDense
import Mathlib.Data.Nat.Size

/-! An explicit stopping time for disk isolation, including labels with
multiple roots. The separation test uses the square-free part. -/
namespace PlanarHgas.DenseRat
open Polynomial Newton Slp.Emit

/-- Fix the scalar left by the Euclidean algorithm before clearing
denominators. The zero polynomial stays zero. -/
def simpleMonic (a : List ℤ) : List ℚ :=
  let b := squarefreePart (asRat a)
  trim (scale (if lc b = 0 then 1 else (lc b)⁻¹) b)

def simpleList (a : List ℤ) : List ℤ :=
  let b := simpleMonic a
  clear (common b) b

private theorem simpleList_map (a : List ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ (intPoly (simpleList a)).map (algebraMap ℤ ℂ) =
      C c * (poly (squarefreePart (asRat a))).map (algebraMap ℝ ℂ) := by
  let b := squarefreePart (asRat a)
  let q := if lc b = 0 then (1 : ℚ) else (lc b)⁻¹
  have hq : q ≠ 0 := by unfold q; split <;> simp_all
  refine ⟨algebraMap ℝ ℂ ((common (simpleMonic a) : ℝ) * q), ?_, ?_⟩
  · exact (map_ne_zero (algebraMap ℝ ℂ)).mpr (mul_ne_zero
      (by exact_mod_cast (common_pos (simpleMonic a)).ne') (Rat.cast_ne_zero.mpr hq))
  · have he : poly (simpleMonic a) = C (q : ℝ) * poly b := by
      rw [simpleMonic, poly_trim, poly_scale]
    rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ, ← Polynomial.map_map, simpleList,
      clear_eq _ (fun _ h => dvd_common h), he, ← mul_assoc, ← map_mul,
      Polynomial.map_mul, Polynomial.map_C]

theorem simpleList_separable {a : List ℤ} (ha : poly (asRat a) ≠ 0) :
    ((intPoly (simpleList a)).map (algebraMap ℤ ℂ)).Separable := by
  obtain ⟨_,hc,he⟩ := simpleList_map a
  rw [he]
  exact Polynomial.Separable.unit_mul (isUnit_C.mpr hc.isUnit)
    (separable_squarefreePart_complex ha)

theorem simpleList_roots (a : List ℤ) (z : ℂ) :
    ((intPoly (simpleList a)).map (algebraMap ℤ ℂ)).eval z = 0 ↔
      ((intPoly a).map (algebraMap ℤ ℂ)).eval z = 0 := by
  obtain ⟨_,hc,he⟩ := simpleList_map a
  rw [he,eval_mul,eval_C,mul_eq_zero,or_iff_right hc,squarefreePart_roots_map,
    ← cast_intPoly,Polynomial.map_map,← IsScalarTower.algebraMap_eq]

def sepBits (a : List ℤ) := sigma0 (deg (asRat (simpleList a))) (bits (simpleList a))

theorem sepBits_bound {a : List ℤ} (ha : poly (asRat a) ≠ 0) {z w : ℂ}
    (hz : ((intPoly a).map (algebraMap ℤ ℂ)).eval z = 0)
    (hw : ((intPoly a).map (algebraMap ℤ ℂ)).eval w = 0) (hne : z ≠ w) :
    1 / (2 : ℝ)^sepBits a < ‖z - w‖ := by
  have hs := simpleList_separable ha
  rw [sepBits,deg_asRat]
  refine root_separation hs (bits_bound _) z ?_ w ?_ hne
  · exact Multiset.mem_toFinset.mpr ((mem_roots hs.ne_zero).mpr ((simpleList_roots a z).mpr hz))
  · exact Multiset.mem_toFinset.mpr ((mem_roots hs.ne_zero).mpr ((simpleList_roots a w).mpr hw))

def widthBits (l r : ℚ) := max l.num.natAbs.size r.num.natAbs.size + 1

theorem widthBits_bound (l r : ℚ) : (r:ℝ) - l ≤ 2^widthBits l r := by
  have hb (q : ℚ) : |(q : ℝ)| ≤ 2^q.num.natAbs.size := by
    rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)).trans ?_
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (Nat.lt_size_self _).le
  have hl := (hb l).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (le_max_left _ r.num.natAbs.size))
  have hr := (hb r).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (le_max_right l.num.natAbs.size _))
  rw [widthBits,pow_succ]
  linarith [le_abs_self (r:ℝ),neg_le_abs (l:ℝ)]

def selectDisk (a : List ℤ) (l r : ℚ) := bisectLabel a l r (widthBits l r + sepBits a)

theorem selectDisk_width (a : List ℤ) (l r : ℚ) :
    ((selectDisk a l r).2 : ℝ) - (selectDisk a l r).1 ≤ 1 / 2^sepBits a := by
  have he := congrArg (fun t : ℚ => (t:ℝ)) (bisectLabel_width a l r (widthBits l r + sepBits a))
  push_cast at he
  rw [selectDisk,he,pow_add]
  have h := widthBits_bound l r
  field_simp
  exact h

/-- Two points in the diameter disk are at distance at most its width.
Here the distinguished point lies on the diameter. -/
theorem disk_distance {u v x : ℝ} {z : ℂ} (hu : u < x) (hv : x < v)
    (h : 0 ≤ diskTest u v z) : ‖z - (x : ℂ)‖ ≤ v-u := by
  apply le_of_sq_le_sq _ (sub_nonneg.mpr (hu.trans hv).le)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  unfold diskTest at h
  nlinarith [sq_nonneg (z.re+x-u-v),mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)]

theorem disk_of_width (a : List ℤ) (p : ℚ × ℚ) (x : ℝ)
    (h : (RootLabel.mk (intPoly a) p.1 p.2).represents x)
    (hb : (p.2 : ℝ) - p.1 ≤ 1 / 2^sepBits a) :
    let (u,v) := p
    (u:ℝ) < x ∧ x < (v:ℝ) ∧ ∀ z : ℂ, ((intPoly a).map (algebraMap ℤ ℂ)).eval z = 0 →
      z ≠ (x:ℂ) → diskTest u v z < 0 := by
  obtain ⟨u,v⟩ := p
  simp only [RootLabel.represents] at h
  have ha : poly (asRat a) ≠ 0 := by
    rw [← cast_intPoly]
    exact fun hz => h.2.1 (by rw [hz,eval_zero])
  have hw : ((intPoly a).map (algebraMap ℤ ℂ)).eval (x:ℂ) = 0 := by
    rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ,← Polynomial.map_map,eval_map]
    change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) _ = 0
    rw [eval₂_at_apply,h.2.2.2.1,map_zero]
  refine ⟨h.1.1,h.1.2,?_⟩
  intro z hz hne
  apply lt_of_not_ge
  intro htest
  exact (sepBits_bound ha hz hw hne).not_ge
    ((disk_distance h.1.1 h.1.2 htest).trans hb)

theorem selectDisk_spec (a : List ℤ) (l r : ℚ) (x : ℝ)
    (h : (RootLabel.mk (intPoly a) l r).represents x) :
    let (u,v) := selectDisk a l r
    (u:ℝ) < x ∧ x < (v:ℝ) ∧ ∀ z : ℂ, ((intPoly a).map (algebraMap ℤ ℂ)).eval z = 0 →
      z ≠ (x:ℂ) → diskTest u v z < 0 := by
  have hs : (RootLabel.mk (intPoly a) (selectDisk a l r).1 (selectDisk a l r).2).represents x :=
    bisectLabel_spec h (widthBits l r + sepBits a)
  have hw := selectDisk_width a l r
  generalize selectDisk a l r = p at hs hw ⊢
  exact disk_of_width a p x hs hw

end PlanarHgas.DenseRat
