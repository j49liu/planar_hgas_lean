import PlanarHgas.Segments
import PlanarHgas.Polar
import Mathlib.Tactic.Linarith

/-! A maximal forward solution is the union of the unique finite segments.
Its domain records exactly the attainable nonnegative times. -/
namespace PlanarHgas
open Set Filter Topology

def lifetime (V : Plane → Plane) (p : Plane) : Set ℝ :=
  {T | 0 ≤ T ∧ ∃ z, z 0 = p ∧ Segment V z T}

open Classical in
noncomputable def trajectory (V : Plane → Plane) (p : Plane) (t : ℝ) : Plane :=
  if h : ∃ z, z 0 = p ∧ Segment V z t then h.choose t else p

variable {V : Plane → Plane} {z : ℝ → Plane} {p : Plane} {T S : ℝ}

theorem zero_mem_lifetime (V : Plane → Plane) (p : Plane) : 0 ∈ lifetime V p := by
  refine ⟨le_rfl, fun _ => p, rfl, continuousOn_const, ?_⟩
  simp

theorem lifetime_down (h : T ∈ lifetime V p) (hs : S ∈ Icc 0 T) : S ∈ lifetime V p := by
  obtain ⟨_, z, hz, sol⟩ := h
  exact ⟨hs.1, z, hz, sol.shorter hs.2⟩

theorem Segment.eq_trajectory (h : Segment V z T) (hV : ContDiff ℝ 1 V) (hz : z 0 = p) :
    EqOn (trajectory V p) z (Icc 0 T) := by
  intro t ht
  have he : ∃ u, u 0 = p ∧ Segment V u t := ⟨z, hz, h.shorter ht.2⟩
  rw [trajectory, dif_pos he]
  exact he.choose_spec.2.unique (h.shorter ht.2) hV (Or.inl (he.choose_spec.1.trans hz.symm))
    (right_mem_Icc.mpr ht.1)

theorem trajectory_zero (hV : ContDiff ℝ 1 V) (p : Plane) : trajectory V p 0 = p := by
  obtain ⟨_, z, hz, sol⟩ := zero_mem_lifetime V p
  exact (sol.eq_trajectory hV hz (left_mem_Icc.mpr le_rfl)).trans hz

theorem trajectory_segment (hV : ContDiff ℝ 1 V) (h : T ∈ lifetime V p) :
    Segment V (trajectory V p) T := by
  obtain ⟨_, z, hz, sol⟩ := h
  have he := sol.eq_trajectory hV hz
  refine ⟨sol.1.congr he, fun t ht => ?_⟩
  rw [he (Ioo_subset_Icc_self ht)]
  exact (sol.2 t ht).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) (fun _ hx => he hx))

/-- The Euclidean norm on the plane. Lean's usual product norm is the max norm. -/
noncomputable def length2 (p : Plane) := radius p.1 p.2

theorem length2_pos {p : Plane} (h : p ≠ 0) : 0 < length2 p := by
  apply Real.sqrt_pos.mpr
  by_cases h₁ : p.1 = 0
  · have hn : p.2 ≠ 0 := fun e => h (Prod.ext h₁ e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)

@[simp] theorem length2_zero : length2 0 = 0 := by simp [length2, radius]

theorem norm_le_length2 (p : Plane) : ‖p‖ ≤ length2 p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h := radius_sq p.1 p.2
  have hn : 0 ≤ radius p.1 p.2 := Real.sqrt_nonneg _
  unfold length2
  apply max_le <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem length2_le (p : Plane) : length2 p ≤ 2 * ‖p‖ := by
  apply Real.sqrt_le_iff.mpr
  have hx := (le_max_left |p.1| |p.2|)
  have hy := (le_max_right |p.1| |p.2|)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := sq_le_sq' (neg_le.mp ((neg_le_abs p.1).trans hx)) ((le_abs_self p.1).trans hx)
  have h2 := sq_le_sq' (neg_le.mp ((neg_le_abs p.2).trans hy)) ((le_abs_self p.2).trans hy)
  exact ⟨by positivity, by nlinarith [sq_nonneg (max |p.1| |p.2|)]⟩

def Lyapunov (V : Plane → Plane) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p : Plane, length2 p < δ →
    ∀ t ∈ lifetime V p, length2 (trajectory V p t) < ε

def ForwardComplete (V : Plane → Plane) : Prop :=
  ∀ p : Plane, ∀ t : ℝ, 0 ≤ t → t ∈ lifetime V p

def GAS (V : Plane → Plane) : Prop :=
  Lyapunov V ∧ ForwardComplete V ∧ ∀ p : Plane, Tendsto (trajectory V p) atTop (𝓝 0)

variable {P Q : Component}

theorem stable_iff_lyapunov (hV : ContDiff ℝ 1 (field P Q)) :
    Stable P Q ↔ Lyapunov (field P Q) := by
  constructor
  · intro hs ε hε
    obtain ⟨δ, hd, h⟩ := hs (ε/2) (by positivity)
    refine ⟨min δ ε, lt_min hd hε, fun p hp t ht => ?_⟩
    rcases ht.1.eq_or_lt with rfl | hpos
    · rw [trajectory_zero hV]
      exact (lt_min_iff.mp hp).2
    have hsmall := (norm_le_length2 p).trans_lt (lt_min_iff.mp hp).1
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hsmall
    have sol := (trajectory_segment hV ht).solves
    have h' := h _ _ _ hpos sol (by simpa [trajectory_zero hV] using hsmall.1)
      (by simpa [trajectory_zero hV] using hsmall.2)
    have hn : ‖trajectory (field P Q) p t‖ < ε/2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
      exact h'
    exact (length2_le _).trans_lt (by linarith)
  · intro hs ε hε
    obtain ⟨δ, hd, h⟩ := hs ε hε
    refine ⟨δ/2, by positivity, fun x y T hT sol hx hy => ?_⟩
    let p : Plane := (x 0, y 0)
    have hn : ‖p‖ < δ/2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
      exact ⟨hx,hy⟩
    have ha := h p ((length2_le _).trans_lt (by linarith)) T
      ⟨hT.le, _, rfl, sol.segment⟩
    rw [sol.segment.eq_trajectory hV (show (x 0,y 0) = p from rfl) (right_mem_Icc.mpr hT.le)] at ha
    have hb := (norm_le_length2 _).trans_lt ha
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hb
    exact hb

end PlanarHgas
