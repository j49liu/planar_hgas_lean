import PlanarHgas.SturmJumps
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Sampling all real sign patterns of a finite polynomial family

The roots of the product of nonzero members cover every point at which
one of those members vanishes. On each bounded complementary interval,
Rolle's theorem supplies a root of the derivative. On either unbounded
interval the pattern is the simultaneous limiting pattern. This includes
the case of an empty family or a family of constant polynomials.
-/

namespace PlanarHgas.Sturm

open Polynomial Filter Set

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Zero members impose a fixed sign and do not contribute any roots. -/
def signProduct (p : ι → ℝ[X]) : ℝ[X] := ∏ i, if p i = 0 then 1 else p i

theorem signProduct_ne_zero (p : ι → ℝ[X]) : signProduct p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split
  · exact one_ne_zero
  · assumption

private theorem signProduct_root (p : ι → ℝ[X]) {i : ι} (hi : p i ≠ 0)
    {x : ℝ} (hx : (p i).eval x = 0) : (signProduct p).eval x = 0 := by
  rw [signProduct, eval_prod, Finset.prod_eq_zero_iff]
  exact ⟨i, Finset.mem_univ _, by rwa [if_neg hi]⟩

private theorem sgn_eq_of_no_root {f : ℝ[X]} {x y : ℝ}
    (h : ∀ z ∈ uIcc x y, f.eval z ≠ 0) : sgn (f.eval x) = sgn (f.eval y) := by
  have hm : (0:ℝ) ∉ uIcc (f.eval x) (f.eval y) := by
    intro hz
    obtain ⟨z,hz',he⟩ := intermediate_value_uIcc
      (f.continuous.continuousOn (s := uIcc x y)) hz
    exact h z hz' he
  rcases (h x left_mem_uIcc).lt_or_gt with hx | hx
  · have hy : f.eval y < 0 :=
      lt_of_not_ge fun he => hm (mem_uIcc.mpr (Or.inl ⟨hx.le,he⟩))
    rw [sgn_neg hx, sgn_neg hy]
  · have hy : 0 < f.eval y :=
      lt_of_not_ge fun he => hm (mem_uIcc.mpr (Or.inr ⟨he,hx.le⟩))
    rw [sgn_pos hx, sgn_pos hy]

theorem signs_eq_of_no_product_root (p : ι → ℝ[X]) {x y : ℝ}
    (h : ∀ z ∈ uIcc x y, (signProduct p).eval z ≠ 0) (i : ι) :
    sgn ((p i).eval x) = sgn ((p i).eval y) := by
  by_cases hi : p i = 0
  · simp [hi]
  exact sgn_eq_of_no_root (fun z hz he => h z hz (signProduct_root p hi he))

theorem top_pattern (p : ι → ℝ[X]) : ∃ x : ℝ, ∀ i, sgn ((p i).eval x) = topSign (p i) :=
  (eventually_all.mpr fun i => top_eventually (p i)).exists

theorem bot_pattern (p : ι → ℝ[X]) : ∃ x : ℝ, ∀ i, sgn ((p i).eval x) = botSign (p i) :=
  (eventually_all.mpr fun i => bot_eventually (p i)).exists

private theorem root_in_finset {f : ℝ[X]} (hf : f ≠ 0) {x : ℝ} :
    x ∈ f.roots.toFinset ↔ f.eval x = 0 := Multiset.mem_toFinset.trans (mem_roots hf)

/-- Adjacent roots bracketing x provide a critical point in the same
component of the complement of the real zero set. -/
private theorem critical_sample {f : ℝ[X]} {x : ℝ} (hx : f.eval x ≠ 0)
    (hl : ∃ y < x, f.eval y = 0) (hr : ∃ y > x, f.eval y = 0) :
    f.derivative ≠ 0 ∧ ∃ y : ℝ, f.derivative.eval y = 0 ∧
      ∀ z ∈ uIcc x y, f.eval z ≠ 0 := by
  have hf : f ≠ 0 := by intro h; simp [h] at hx
  let L := f.roots.toFinset.filter (· < x)
  let R := f.roots.toFinset.filter (x < ·)
  obtain ⟨u,hu,hu'⟩ := hl
  obtain ⟨v,hv,hv'⟩ := hr
  have hL : L.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨(root_in_finset hf).mpr hu',hu⟩⟩
  have hR : R.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨(root_in_finset hf).mpr hv',hv⟩⟩
  let a := L.max' hL
  let b := R.min' hR
  obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp (L.max'_mem hL)
  obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp (R.min'_mem hR)
  have hab : f.eval a = f.eval b :=
    ((root_in_finset hf).mp ha).trans ((root_in_finset hf).mp hb).symm
  have hne : f.derivative ≠ 0 := by
    intro hd
    have he := eq_C_of_derivative_eq_zero hd
    rw [he, eval_C] at hu'
    exact hx (by rw [he, eval_C, hu'])
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_zero (f' := fun t => f.derivative.eval t)
    (ha'.trans hb') f.continuous.continuousOn hab (fun t _ => f.hasDerivAt t)
  refine ⟨hne,y,hy',?_⟩
  intro z hz hz'
  have hzL : a < z := (mem_uIcc.mp hz).elim
    (fun h => ha'.trans_le h.1) (fun h => hy.1.trans_le h.1)
  have hzR : z < b := (mem_uIcc.mp hz).elim
    (fun h => h.2.trans_lt hy.2) (fun h => h.2.trans_lt hb')
  have hz0 := (root_in_finset hf).mpr hz'
  rcases lt_trichotomy z x with h | rfl | h
  · exact hzL.not_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz0,h⟩))
  · exact hx hz'
  · exact hzR.not_ge (Finset.min'_le R z (Finset.mem_filter.mpr ⟨hz0,h⟩))

theorem sign_samples (p : ι → ℝ[X]) (x : ℝ) :
    let f := signProduct p
    (∃ y : ℝ, f.eval y = 0 ∧ ∀ i, sgn ((p i).eval y) = sgn ((p i).eval x)) ∨
    (f.derivative ≠ 0 ∧ ∃ y : ℝ, f.derivative.eval y = 0 ∧
      ∀ i, sgn ((p i).eval y) = sgn ((p i).eval x)) ∨
    (∀ i, topSign (p i) = sgn ((p i).eval x)) ∨
    (∀ i, botSign (p i) = sgn ((p i).eval x)) := by
  dsimp only
  by_cases hx : (signProduct p).eval x = 0
  · exact Or.inl ⟨x,hx,fun _ => rfl⟩
  right
  by_cases hr : ∃ y > x, (signProduct p).eval y = 0
  · by_cases hl : ∃ y < x, (signProduct p).eval y = 0
    · obtain ⟨hne,y,hy,hfree⟩ := critical_sample hx hl hr
      exact Or.inl ⟨hne,y,hy,fun i => (signs_eq_of_no_product_root p hfree i).symm⟩
    have he : ∀ᶠ y in atBot, ∀ i, sgn ((p i).eval y) = botSign (p i) :=
      eventually_all.mpr fun i => bot_eventually (p i)
    obtain ⟨y,hy,hy'⟩ := ((eventually_lt_atBot x).and he).exists
    have hfree : ∀ z ∈ uIcc x y, (signProduct p).eval z ≠ 0 := by
      rw [uIcc_of_ge hy.le]
      intro z hz hzero
      rcases hz.2.eq_or_lt with rfl | h
      · exact hx hzero
      · exact hl ⟨z,h,hzero⟩
    exact Or.inr (Or.inr (fun i => (hy' i).symm.trans (signs_eq_of_no_product_root p hfree i).symm))
  · have he : ∀ᶠ y in atTop, ∀ i, sgn ((p i).eval y) = topSign (p i) :=
      eventually_all.mpr fun i => top_eventually (p i)
    obtain ⟨y,hy,hy'⟩ := ((eventually_gt_atTop x).and he).exists
    have hfree : ∀ z ∈ uIcc x y, (signProduct p).eval z ≠ 0 := by
      rw [uIcc_of_le hy.le]
      intro z hz hzero
      rcases hz.1.eq_or_lt with rfl | h
      · exact hx hzero
      · exact hr ⟨z,h,hzero⟩
    exact Or.inr (Or.inl (fun i => (hy' i).symm.trans (signs_eq_of_no_product_root p hfree i).symm))

/-- The four finite tests are necessary and sufficient. If the derivative
vanishes identically then its root finset is empty. -/
theorem realizes_iff_samples (p : ι → ℝ[X]) (s : ι → ℤ) :
    (∃ x : ℝ, ∀ i, sgn ((p i).eval x) = s i) ↔
    (∃ x ∈ (signProduct p).roots.toFinset, ∀ i, sgn ((p i).eval x) = s i) ∨
    (∃ x ∈ (signProduct p).derivative.roots.toFinset, ∀ i, sgn ((p i).eval x) = s i) ∨
    (∀ i, topSign (p i) = s i) ∨ (∀ i, botSign (p i) = s i) := by
  constructor
  · rintro ⟨x,hx⟩
    rcases sign_samples p x with ⟨y,hy,h⟩ | ⟨hne,y,hy,h⟩ | h | h
    · exact Or.inl ⟨y,(root_in_finset (signProduct_ne_zero p)).mpr hy,fun i => (h i).trans (hx i)⟩
    · exact Or.inr (Or.inl ⟨y,(root_in_finset hne).mpr hy,fun i => (h i).trans (hx i)⟩)
    · exact Or.inr (Or.inr (Or.inl (fun i => (h i).trans (hx i))))
    · exact Or.inr (Or.inr (Or.inr (fun i => (h i).trans (hx i))))
  · rintro (⟨x,_,hx⟩ | ⟨x,_,hx⟩ | h | h)
    · exact ⟨x,hx⟩
    · exact ⟨x,hx⟩
    · obtain ⟨x,hx⟩ := top_pattern p
      exact ⟨x,fun i => (hx i).trans (h i)⟩
    · obtain ⟨x,hx⟩ := bot_pattern p
      exact ⟨x,fun i => (hx i).trans (h i)⟩

end
end PlanarHgas.Sturm
