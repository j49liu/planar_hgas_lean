import PlanarHgas.ClearLists
import PlanarHgas.Preprocessing

/-! From a dense rational field to the two univariate polynomials of
the invariant-ray test. The vertical component is the last coefficient. -/

namespace PlanarHgas.GasInput
open DenseRat Sturm Polynomial

variable {d : ℕ}

noncomputable def realCoeffs (a : Fin (d+1) → ℚ) := fun i => (a i : ℝ)

def radialList (a b : Fin (d+1) → ℚ) : List ℚ :=
  DenseRat.add (List.ofFn a) (0 :: List.ofFn b)

def angularList (a b : Fin (d+1) → ℚ) : List ℚ :=
  DenseRat.sub (List.ofFn b) (0 :: List.ofFn a)

variable (a b : Fin (d+1) → ℚ)

theorem chart_list : poly (List.ofFn a) = chartPoly d (realCoeffs a) := by
  apply Polynomial.funext
  intro t
  rw [poly_eval,chartPoly_eval]
  simp [dense,realCoeffs,-List.ofFn_succ]
  exact Fintype.sum_equiv (finCongr List.length_ofFn) _ _ (fun i => rfl)

theorem radialList_eq :
    poly (radialList a b) = polyA d (realCoeffs a) (realCoeffs b) := by
  simp [radialList,poly_add,poly_cons,chart_list,polyA,-List.ofFn_succ]

theorem angularList_eq :
    poly (angularList a b) = polyB d (realCoeffs a) (realCoeffs b) := by
  simp [angularList,poly_sub,poly_cons,chart_list,polyB,-List.ofFn_succ]

theorem vertical_eq : dense d (realCoeffs a) 0 1 = (a (Fin.last d) : ℝ) := by
  unfold dense
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp [realCoeffs]
  · intro i _ hi
    have hl : i.val < d := by
      have h : i.val ≠ d := fun h => hi (Fin.ext h)
      omega
    rw [zero_pow (by omega : d-i.val ≠ 0),mul_zero,zero_mul]
  · simp

def hasRay (a b : Fin (d+1) → ℚ) : Bool :=
  decide (a (Fin.last d) = 0) || !rootFree (angularList a b)

def raysAttract (a b : Fin (d+1) → ℚ) : Bool :=
  decide (a (Fin.last d) = 0 → b (Fin.last d) < 0) &&
    negativeAtRoots (angularList a b) (radialList a b)

theorem hasRay_spec :
    hasRay a b = true ↔ dense d (realCoeffs a) 0 1 = 0 ∨
      ∃ t, (polyB d (realCoeffs a) (realCoeffs b)).eval t = 0 := by
  simp only [hasRay,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,rootFree_spec,
    angularList_eq,vertical_eq,decide_eq_true_eq,Rat.cast_eq_zero]
  push Not
  rfl

theorem raysAttract_spec :
    raysAttract a b = true ↔
      (dense d (realCoeffs a) 0 1 = 0 → dense d (realCoeffs b) 0 1 < 0) ∧
      ∀ t, (polyB d (realCoeffs a) (realCoeffs b)).eval t = 0 →
        (polyA d (realCoeffs a) (realCoeffs b)).eval t < 0 := by
  simp only [raysAttract,Bool.and_eq_true,decide_eq_true_eq,negativeAtRoots_spec,
    angularList_eq,radialList_eq,vertical_eq,Rat.cast_eq_zero,Rat.cast_lt_zero]

end PlanarHgas.GasInput
