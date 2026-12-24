import PlanarHgas.DenseRat
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Elimination for linear equations on polynomial coefficients

The unknown is a polynomial of degree less than `n`. At each step we apply the
linear map to the highest remaining monomial. We use a nonzero coefficient of
its image to eliminate that column, solve the smaller system, then recover
the coefficient by substitution. A zero column needs no pivot.
-/

namespace PlanarHgas.DenseRat

open Polynomial

theorem coeff_poly (a : List ℚ) (i : ℕ) : (poly a).coeff i = (a[i]?.getD 0 : ℚ) := by
  induction a generalizing i with
  | nil => simp
  | cons x a ih =>
    cases i with
    | zero => simp [poly_cons]
    | succ i => rw [poly_cons, coeff_add, coeff_C, coeff_X_mul, ih]; simp

private def ratio (w y : List ℚ) : ℚ := y[deg w]?.getD 0 / lc w

private theorem ratio_eq (w y : List ℚ) :
    (ratio w y : ℝ) = (poly y).coeff (poly w).natDegree / (poly w).leadingCoeff := by
  rw [ratio, Rat.cast_div, deg_eq, lc_eq, coeff_poly]

private def project (w y : List ℚ) : List ℚ := sub y (scale (ratio w y) w)

private noncomputable def projection (w : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun y := y - (y.coeff w.natDegree / w.leadingCoeff) • w
  map_add' y z := by
    rw [coeff_add, add_div, add_smul, add_sub_add_comm]
  map_smul' c y := by
    rw [RingHom.id_apply, coeff_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]

private theorem projection_self (w : ℝ[X]) : projection w w = 0 := by
  by_cases hw : w = 0
  · rw [hw, map_zero]
  change w - (w.leadingCoeff / w.leadingCoeff) • w = 0
  rw [div_self (leadingCoeff_ne_zero.mpr hw), one_smul, sub_self]

private theorem poly_project (w y : List ℚ) :
    poly (project w y) = projection (poly w) (poly y) := by
  rw [project, poly_sub, poly_scale, ratio_eq, ← smul_eq_C_mul]
  rfl

private theorem recover {w u a : List ℚ}
    (h : projection (poly w) (poly u) = projection (poly w) (poly a)) :
    poly u + ((ratio w a : ℝ) - (ratio w u : ℝ)) • poly w = poly a := by
  rw [ratio_eq, ratio_eq, sub_smul]
  change poly u - _ • poly w = poly a - _ • poly w at h
  rw [add_sub_left_comm, h, add_sub_cancel]

private def basisTerm (n : ℕ) : List ℚ := shift n [1]

private theorem poly_basisTerm (n : ℕ) : poly (basisTerm n) = X ^ n := by
  simp [basisTerm, poly_shift, poly_cons]

/-- Solve a consistent linear system given as a map on coefficient lists.
The unknown has at most `n` coefficients. -/
def linearSolve : ℕ → (List ℚ → List ℚ) → List ℚ → List ℚ
  | 0, _, _ => []
  | n + 1, f, a =>
    let e := basisTerm n
    let w := f e
    let u := linearSolve n (fun b => project w (f b)) (project w a)
    add u (scale (ratio w a - ratio w (f u)) e)

private theorem remove_top {n : ℕ} {p : ℝ[X]} (hp : p ∈ degreeLT ℝ (n + 1)) :
    p - p.coeff n • X ^ n ∈ degreeLT ℝ n := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp ⊢
  intro m hm
  rw [coeff_sub, coeff_smul, smul_eq_mul, coeff_X_pow]
  rcases eq_or_lt_of_le hm with rfl | h
  · simp
  · simp [h.ne', hp m h]

/-- Correctness of elimination under the sole assumption of consistency.
The real solution witnessing consistency need not have rational coefficients. -/
theorem linearSolve_spec (n : ℕ) (f : List ℚ → List ℚ) (a : List ℚ)
    (L : ℝ[X] →ₗ[ℝ] ℝ[X]) (hf : ∀ b, poly (f b) = L (poly b))
    (hex : ∃ p ∈ degreeLT ℝ n, L p = poly a) :
    poly (linearSolve n f a) ∈ degreeLT ℝ n ∧ L (poly (linearSolve n f a)) = poly a := by
  induction n generalizing L f a with
  | zero =>
    obtain ⟨p, hp, he⟩ := hex
    have hp0 : p = 0 := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
      ext i
      rw [hp i (Nat.zero_le i), coeff_zero]
    rw [linearSolve, poly_nil, ← hp0]
    exact ⟨hp, he⟩
  | succ n ih =>
    let e := basisTerm n
    let w := f e
    let g := fun b => project w (f b)
    let u := linearSolve n g (project w a)
    let M := (projection (poly w)).comp L
    have hg (b) : poly (g b) = M (poly b) := by
      rw [show g b = project w (f b) from rfl, poly_project, hf b]
      rfl
    have hsol : ∃ p ∈ degreeLT ℝ n, M p = poly (project w a) := by
      obtain ⟨p, hp, he⟩ := hex
      refine ⟨_, remove_top hp, ?_⟩
      have hw : L (X ^ n) = poly w := by rw [show w = f e from rfl, hf, poly_basisTerm]
      rw [LinearMap.comp_apply, map_sub, map_smul, hw, he, map_sub, map_smul,
        projection_self, smul_zero, sub_zero, poly_project]
    obtain ⟨hu, he⟩ := ih g (project w a) M hg hsol
    change poly u ∈ degreeLT ℝ n at hu
    change projection (poly w) (L (poly u)) = poly (project w a) at he
    rw [← hf, poly_project] at he
    change poly (add u (scale (ratio w a - ratio w (f u)) e)) ∈ degreeLT ℝ (n + 1) ∧
      L (poly (add u (scale (ratio w a - ratio w (f u)) e))) = poly a
    rw [poly_add, poly_scale, ← smul_eq_C_mul, Rat.cast_sub]
    constructor
    · apply Submodule.add_mem _ (degreeLT_mono (Nat.le_succ n) hu)
      apply Submodule.smul_mem
      rw [poly_basisTerm, mem_degreeLT, degree_X_pow]
      exact_mod_cast Nat.lt_succ_self n
    · rw [map_add, map_smul, ← hf, ← hf]
      exact recover he

end PlanarHgas.DenseRat
