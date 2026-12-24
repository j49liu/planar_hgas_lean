import PlanarHgas.PoleSums
import PlanarHgas.PartialFractions
import PlanarHgas.Intsign
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Lemma 4.2 for arbitrary multiplicities. We use the coefficient of
the simple pole in the partial fraction expansion as the residue. -/
namespace PlanarHgas
open Complex Polynomial MeasureTheory

private theorem complex_eval (P : ℝ[X]) (t : ℝ) :
    (P.map ofRealHom).eval (t : ℂ) = Complex.ofReal (P.eval t) := by
  rw [eval_map]
  exact eval₂_at_apply ofRealHom t

/-- The expansion and its integral use the same coefficients. The
simple-pole coefficients sum to zero even if some poles cancel. -/
theorem residue_formula {A D : ℝ[X]} (h : A = 0 ∨ A.natDegree + 2 ≤ D.natDegree)
    (hne : ∀ t : ℝ, D.eval t ≠ 0) :
    let B := D.map ofRealHom
    let s := B.roots.toFinset
    let J := ∫ t : ℝ, A.eval t / D.eval t
    ∃ c : ℂ → ℕ → ℂ, (∑ z ∈ s, c z 0) = 0 ∧
      (∀ t : ℂ, B.eval t ≠ 0 → (A.map ofRealHom).eval t / B.eval t =
        ∑ z ∈ s, ∑ j ∈ Finset.range (B.rootMultiplicity z), c z j / (t-z)^(j+1)) ∧
      let S := ∑ z ∈ s with 0 < z.im, c z 0
      (J : ℂ) = 2 * Real.pi * I * S ∧ S.re = 0 ∧ J = -2 * Real.pi * S.im := by
  intro B s J
  have hd : D ≠ 0 := fun e => hne 0 (by simp [e])
  have hb : B ≠ 0 := Polynomial.map_ne_zero hd
  have gap : A.map ofRealHom = 0 ∨ (A.map ofRealHom).natDegree + 2 ≤ B.natDegree := by
    rcases h with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simpa only [B,natDegree_map] using h)
  obtain ⟨c, hs, he⟩ := proper_fractions (IsAlgClosed.splits B) hb gap
  refine ⟨c, hs, he, ?_⟩
  have hnc (t : ℝ) : B.eval (t : ℂ) ≠ 0 := by
    unfold B
    rw [complex_eval]
    exact ofReal_ne_zero.mpr (hne t)
  have root (z : ℂ) (hz : z ∈ s) : B.IsRoot z :=
    (mem_roots hb).mp (Multiset.mem_toFinset.mp hz)
  have hn (z : ℂ) (hz : z ∈ s) : z.im ≠ 0 := by
    intro hzero
    have e : (z.re : ℂ) = z := by simp [Complex.ext_iff, hzero]
    apply hnc z.re
    rw [e]
    exact root z hz
  refine integral_of_fractions s id (fun z => B.rootMultiplicity z) c hn
    (fun z hz => (rootMultiplicity_pos hb).mpr (root z hz)) hs (intsign_field h hne).2.1 ?_
  intro t
  simpa only [B, complex_eval, ofReal_div, id_eq] using he (t : ℂ) (hnc t)

end PlanarHgas
