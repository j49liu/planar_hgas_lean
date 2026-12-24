import PlanarHgas.QuasiSparse
import PlanarHgas.SturmAlgorithm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Executable test at all weighted angular zeros

Two axis tests for each sign and four ordinary univariate sign queries
suffice. Each quadrant includes its horizontal endpoint in the polynomial
query. A separate axis test accounts for any power removed there. The
same procedure handles an identically zero angular polynomial.
-/

namespace PlanarHgas.Quasi.Input

open DenseRat

variable {p q k l : ℕ} {f g : Form} {x y : ℝ}

def flags : List ℚ := [1,-1]

def atAxis (f g : Form) (s t : ℚ) : Bool :=
  decide (atPoint f s t = 0 → atPoint g s t < 0)

def tests (p : ℕ) (f g : Form) : Bool :=
  flags.all fun s => atAxis f g s 0 && atAxis f g 0 s &&
    flags.all fun t => Sturm.negativeAtRoots (chart p s t f) (chart p s t g)

private theorem flag_ne_zero {s : ℚ} (hs : s ∈ flags) : (s:ℝ) ≠ 0 := by
  simp [flags] at hs
  rcases hs with rfl | rfl <;> norm_num

private theorem flag_factor (x : ℝ) : ∃ s ∈ flags, x = (s:ℝ)*|x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp [flags], by simp [abs_of_nonneg h]⟩
  · exact ⟨-1, by simp [flags], by simp [abs_of_nonpos h]⟩

private theorem atAxis_spec (f g : Form) (s t : ℚ) :
    atAxis f g s t = true ↔ (value f s t = 0 → value g s t < 0) := by
  rw [atAxis,decide_eq_true_eq,← atPoint_eq,← atPoint_eq]
  norm_cast

private theorem tests_iff (p : ℕ) (f g : Form) :
    tests p f g = true ↔ ∀ s ∈ flags,
      ((value f s 0 = 0 → value g s 0 < 0) ∧ (value f 0 s = 0 → value g 0 s < 0)) ∧
      ∀ t ∈ flags, ∀ u : ℝ, (poly (chart p s t f)).eval u = 0 →
        (poly (chart p s t g)).eval u < 0 := by
  simp only [tests, List.all_eq_true, Bool.and_eq_true, atAxis_spec, Rat.cast_zero,
    Sturm.negativeAtRoots_spec]

private theorem mul_neg_iff_of_pos_left {x y : ℝ} (hx : 0 < x) : x*y < 0 ↔ y < 0 := by
  simp [mul_neg_iff,hx,not_lt.mpr hx.le]

private theorem scale_iff (hf : Correct p q k f) (hg : Correct p q l g) {r : ℝ} (hr : 0 < r) :
    (value f (r^p*x) (r^q*y) = 0 → value g (r^p*x) (r^q*y) < 0) ↔
      (value f x y = 0 → value g x y < 0) := by
  rw [hf.weight.scale,hg.weight.scale,mul_eq_zero,
    or_iff_right (pow_ne_zero _ hr.ne'),mul_neg_iff_of_pos_left (pow_pos hr _)]

private theorem normalize (hp : 0 < p) (hq : 0 < q) (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ OnS p q (r^p*x) (r^q*y) := by
  let h := x^(2*q)+y^(2*p)
  have hs : 0 < h := by
    have hx := (even_two_mul q).pow_nonneg x
    have hy := (even_two_mul p).pow_nonneg y
    rcases hn with hn | hn
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hx (pow_ne_zero _ hn).symm) hy
    · exact add_pos_of_nonneg_of_pos hx (lt_of_le_of_ne hy (pow_ne_zero _ hn).symm)
  let r := h⁻¹ ^ (((2*p*q:ℕ):ℝ)⁻¹)
  have hr : r^(2*p*q) = h⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_nonneg.mpr hs.le) (by positivity)
  refine ⟨r, Real.rpow_pos_of_pos (inv_pos.mpr hs) _, ?_⟩
  rw [OnS, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    show p*(2*q) = 2*p*q by ring, show q*(2*p) = 2*p*q by ring,
    ← mul_add, hr]
  exact inv_mul_cancel₀ hs.ne'

private theorem scale_factor {x : ℝ} (hp : 0 < p) (hx : x ≠ 0) :
    ∃ s ∈ flags, ∃ r : ℝ, 0 < r ∧ x = r^p*(s:ℝ) := by
  obtain ⟨s,hs,he⟩ := flag_factor x
  refine ⟨s,hs, |x| ^ (p:ℝ)⁻¹, Real.rpow_pos_of_pos (abs_pos.mpr hx) _, ?_⟩
  rw [Real.rpow_inv_natCast_pow (abs_nonneg x) hp.ne',mul_comm]
  exact he

theorem tests_spec (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hf : Correct p q k f) (hg : Correct p q l g) :
    tests p f g = true ↔
      ∀ x y : ℝ, OnS p q x y → value f x y = 0 → value g x y < 0 := by
  rw [tests_iff]
  constructor
  · intro H x y hs
    by_cases hx : x = 0
    · subst x
      have hy : y ≠ 0 := by
        intro he
        simp [OnS,he,zero_pow (by omega : 2*p ≠ 0),zero_pow (by omega : 2*q ≠ 0)] at hs
      obtain ⟨t,ht,r,hr,rfl⟩ := scale_factor hq hy
      simpa only [mul_zero] using
        (scale_iff hf hg (x := 0) (y := t) hr).mpr (H t ht).1.2
    obtain ⟨s,hs,r,hr,hx'⟩ := scale_factor hp hx
    let z := y/r^q
    have hy : y = r^q*z := (mul_div_cancel₀ _ (pow_pos hr _).ne').symm
    rw [hx',hy,scale_iff hf hg hr]
    by_cases hz : z = 0
    · rw [hz]; exact (H s hs).1.1
    obtain ⟨t,ht,he⟩ := flag_factor z
    let u := Real.sqrt (|z|^p)
    have hu : |z|^p = u^2 := (Real.sq_sqrt (by positivity)).symm
    rw [he,chart_eq hp hq hc hf s t hu,chart_eq hp hq hc hg s t hu,
      mul_eq_zero,or_iff_right (pow_ne_zero _ (abs_pos.mpr hz).ne'),
      mul_neg_iff_of_pos_left (pow_pos (abs_pos.mpr hz) _)]
    exact (H s hs).2 t ht u
  · intro H
    have hall (x y : ℝ) (hn : x ≠ 0 ∨ y ≠ 0) :
        value f x y = 0 → value g x y < 0 := by
      obtain ⟨r,hr,hs⟩ := normalize hp hq hn
      exact (scale_iff hf hg hr).mp (H _ _ hs)
    intro s hs
    have hne := flag_ne_zero hs
    refine ⟨⟨hall _ _ (Or.inl hne), hall _ _ (Or.inr hne)⟩,?_⟩
    intro t _ u hu
    let r := (u^2) ^ (p:ℝ)⁻¹
    have hr : 0 ≤ r := Real.rpow_nonneg (sq_nonneg u) _
    have hr' : r^p = u^2 := Real.rpow_inv_natCast_pow (sq_nonneg _) hp.ne'
    have hh := hall s (t*r) (Or.inl hne)
    rw [chart_eq hp hq hc hf s t hr',chart_eq hp hq hc hg s t hr',hu,mul_zero] at hh
    exact neg_of_mul_neg_right (hh rfl) (pow_nonneg hr _)

end PlanarHgas.Quasi.Input
