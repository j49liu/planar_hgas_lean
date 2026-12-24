import PlanarHgas.InputChecks

/-! Rational bisection for a labelled real root. At an exact midpoint
root we keep the middle half, so both new endpoints are still nonroots. -/

namespace PlanarHgas.DenseRat
open Polynomial Set Sturm

def halveLabel (a : List ℤ) (l r : ℚ) : ℚ × ℚ :=
  let m := (l+r)/2
  if value (asRat a) m = 0 then ((l+m)/2,(m+r)/2)
  else if 0 < intervalCount (asRat a) l m then (l,m) else (m,r)

def bisectLabel (a : List ℤ) (l r : ℚ) : ℕ → ℚ × ℚ
  | 0 => (l,r)
  | k+1 => let p := bisectLabel a l r k
           halveLabel a p.1 p.2

theorem halveLabel_width (a : List ℤ) (l r : ℚ) :
    (halveLabel a l r).2 - (halveLabel a l r).1 = (r-l)/2 := by
  unfold halveLabel
  dsimp
  split
  · dsimp; ring
  · split <;> dsimp <;> ring

theorem bisectLabel_width (a : List ℤ) (l r : ℚ) (k : ℕ) :
    (bisectLabel a l r k).2 - (bisectLabel a l r k).1 = (r-l)/2^k := by
  induction k with
  | zero => simp [bisectLabel]
  | succ k ih => rw [bisectLabel,halveLabel_width,ih,pow_succ]; field_simp

private theorem restrict_label {a : List ℤ} {l r u v : ℚ} {x : ℝ}
    (h : (RootLabel.mk (intPoly a) l r).represents x) (hl : (l : ℝ) ≤ u)
    (hr : (v : ℝ) ≤ r) (hu : (u : ℝ) < x) (hv : x < (v : ℝ)) :
    (RootLabel.mk (intPoly a) u v).represents x := by
  simp only [RootLabel.represents] at h ⊢
  obtain ⟨_,hl',hr',he,huniq⟩ := h
  refine ⟨⟨hu,hv⟩,?_,?_,he,?_⟩
  · rcases hl.eq_or_lt with h|h
    · rwa [← h]
    · exact fun ht => hu.ne (huniq u ⟨h,hu.trans_le (hv.le.trans hr)⟩ ht)
  · rcases hr.eq_or_lt with h|h
    · rwa [h]
    · exact fun ht => hv.ne' (huniq v ⟨hl.trans_lt (hu.trans hv),h⟩ ht)
  · exact fun y hy => huniq y ⟨hl.trans_lt hy.1,hy.2.trans_le hr⟩

theorem halveLabel_spec {a : List ℤ} {l r : ℚ} {x : ℝ}
    (h : (RootLabel.mk (intPoly a) l r).represents x) :
    (RootLabel.mk (intPoly a) (halveLabel a l r).1 (halveLabel a l r).2).represents x := by
  let m := (l+r)/2
  have hm : (m : ℝ) = (l+r:ℝ)/2 := by simp [m]
  have h' := h
  simp only [RootLabel.represents,cast_intPoly,mem_Ioo] at h'
  obtain ⟨⟨hl,hr⟩,h0,_,he,hu⟩ := h'
  have hlm : (l : ℝ) < m := by linarith
  have hmr : (m : ℝ) < r := by linarith
  have hne : poly (asRat a) ≠ 0 := fun hz => h0 (by simp [hz])
  have hv : value (asRat a) m = 0 ↔ (m : ℝ) = x := by
    rw [← Rat.cast_eq_zero (α := ℝ),value_eq]
    exact ⟨hu _ ⟨hlm,hmr⟩,fun e => by rwa [e]⟩
  have hi : 0 < intervalCount (asRat a) l m ↔ x < (m : ℝ) := by
    rw [intervalCount_pos hne (by exact_mod_cast hlm)]
    refine ⟨?_, fun hx => ⟨x,⟨hl,hx⟩,he⟩⟩
    rintro ⟨y,⟨hy,hy'⟩,hz⟩
    rwa [← hu y ⟨hy,hy'.trans hmr⟩ hz]
  unfold halveLabel
  dsimp only
  rw [if_congr hv rfl rfl,if_congr hi rfl rfl]
  split
  · apply restrict_label h <;> dsimp <;> push_cast <;> linarith
  · split
    · exact restrict_label h le_rfl hmr.le hl (by assumption)
    · rename_i hne hlt
      exact restrict_label h hlm.le le_rfl (lt_of_le_of_ne (le_of_not_gt hlt) hne) hr

theorem bisectLabel_spec {a : List ℤ} {l r : ℚ} {x : ℝ}
    (h : (RootLabel.mk (intPoly a) l r).represents x) (k : ℕ) :
    (RootLabel.mk (intPoly a) (bisectLabel a l r k).1 (bisectLabel a l r k).2).represents x := by
  induction k with
  | zero => exact h
  | succ k ih => exact halveLabel_spec ih

end PlanarHgas.DenseRat
