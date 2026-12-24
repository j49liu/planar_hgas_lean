import PlanarHgas.MobiusGeometry
import Mathlib.FieldTheory.Separable

/-! Rational isolating disks for individual real algebraic numbers in Theorem 7.6. -/

namespace PlanarHgas
open Polynomial Filter Topology

/-- A real algebraic number is a root of a nonzero separable rational polynomial. -/
theorem algebraic_polynomial {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ p : ℚ[X], p ≠ 0 ∧ p.Separable ∧ (p.map (algebraMap ℚ ℂ)).eval (x : ℂ) = 0 := by
  refine ⟨minpoly ℚ x, minpoly.ne_zero hx.isIntegral,
    (minpoly.irreducible hx.isIntegral).separable, ?_⟩
  change (Polynomial.map (algebraMap ℚ ℂ) _).eval (algebraMap ℝ ℂ x) = 0
  rw [eval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval, map_zero]

-- When both endpoints tend to x, each other point eventually lies strictly
-- outside the disk. Finiteness gives a common neighborhood of endpoint pairs.
private theorem small_disk (x : ℝ) (s : Finset ℂ) (hs : (x : ℂ) ∉ s) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (x, x), ∀ z ∈ s, diskTest q.1 q.2 z < 0 := by
  apply (eventually_all_finset s).mpr
  intro z hz
  have hne : z ≠ (x : ℂ) := fun he => hs (he ▸ hz)
  have hdist := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hc : Continuous (fun q : ℝ × ℝ => diskTest q.1 q.2 z) := by
    unfold diskTest
    fun_prop
  apply hc.continuousAt.eventually_lt continuousAt_const
  change diskTest x x z < 0
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at hdist
  unfold diskTest
  linarith only [hdist]

/-- Inside any prescribed open interval containing x, choose a rational
diameter whose closed disk contains exactly x among the complex roots of p. -/
theorem isolating_disk_between {p : ℚ[X]} {x a b : ℝ} (hp : p ≠ 0)
    (hx : (p.map (algebraMap ℚ ℂ)).eval (x : ℂ) = 0) (ha : a < x) (hb : x < b) :
    ∃ u v : ℚ, a < (u : ℝ) ∧ (u : ℝ) < x ∧ x < (v : ℝ) ∧ (v : ℝ) < b ∧
      p.eval u ≠ 0 ∧ p.eval v ≠ 0 ∧
      ∀ z : ℂ, (z ∈ (p.map (algebraMap ℚ ℂ)).roots ∧ 0 ≤ diskTest u v z) ↔ z = (x : ℂ) := by
  classical
  let P := p.map (algebraMap ℚ ℂ)
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hp
  let s := P.roots.toFinset.erase (x : ℂ)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp
    (small_disk x s (Finset.notMem_erase _ _))
  obtain ⟨u, hu, hux⟩ := exists_rat_btwn (max_lt ha (sub_lt_self x hδ))
  obtain ⟨v, hxv, hv⟩ := exists_rat_btwn (lt_min hb (lt_add_of_pos_right x hδ))
  obtain ⟨hau, huδ⟩ := max_lt_iff.mp hu
  obtain ⟨hvb, hvδ⟩ := lt_min_iff.mp hv
  have hclose : dist ((u : ℝ), (v : ℝ)) (x, x) < δ := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    constructor <;> constructor <;> linarith
  have hiso (z : ℂ) : (z ∈ P.roots ∧ 0 ≤ diskTest u v z) ↔ z = (x : ℂ) := by
    constructor
    · rintro ⟨hz, htest⟩
      by_contra hne
      have hzs : z ∈ s := Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr hz⟩
      exact htest.not_gt (hnear hclose z hzs)
    · rintro rfl
      refine ⟨(mem_roots hP).mpr hx, ?_⟩
      simpa [diskTest] using (mul_pos (sub_pos.mpr hux) (sub_pos.mpr hxv)).le
  have endpoint (q : ℚ) (hne : (q : ℝ) ≠ x) (hd : diskTest u v (q : ℂ) = 0) :
      p.eval q ≠ 0 := by
    intro he
    have hq : (q : ℂ) ∈ P.roots := by
      apply (mem_roots hP).mpr
      change (p.map (algebraMap ℚ ℂ)).eval (algebraMap ℚ ℂ q) = 0
      rw [eval_map_apply, he, map_zero]
    exact hne (by simpa using congrArg Complex.re ((hiso _).mp ⟨hq, hd.ge⟩))
  exact ⟨u, v, hau, hux, hxv, hvb, endpoint u hux.ne (by simp [diskTest]),
    endpoint v hxv.ne' (by simp [diskTest]), hiso⟩

/-- A rational interval that isolates x even in its closed diameter disk. -/
theorem isolating_disk {p : ℚ[X]} {x : ℝ} (hp : p ≠ 0)
    (hx : (p.map (algebraMap ℚ ℂ)).eval (x : ℂ) = 0) :
    ∃ u v : ℚ, (u : ℝ) < x ∧ x < (v : ℝ) ∧ p.eval u ≠ 0 ∧ p.eval v ≠ 0 ∧
      ∀ z ∈ (p.map (algebraMap ℚ ℂ)).roots, z ≠ (x : ℂ) → diskTest u v z < 0 := by
  obtain ⟨u, v, _, hu, hv, _, hpu, hpv, hiso⟩ :=
    isolating_disk_between hp hx (sub_lt_self x one_pos) (lt_add_of_pos_right x one_pos)
  exact ⟨u, v, hu, hv, hpu, hpv, fun z hz hne =>
    lt_of_not_ge fun hd => hne ((hiso z).mp ⟨hz, hd⟩)⟩

end PlanarHgas
