import PlanarHgas.ProductApprox
import PlanarHgas.DenseProduct
import PlanarHgas.TraceRows

/-! Explicit product labels for the pairwise trace test. -/
namespace PlanarHgas.DenseRat
open Polynomial Slp.Emit

def intervalForProduct (s t : Summand) (k : ℕ) (p : List ℤ) : Summand :=
  let b := sepBits p
  let η := 1 / (2 : ℚ)^b
  let c := pairMid s t k b
  (1,simpleList p,c-η/2,c+η/2)

theorem labelled_nonzero {s : Summand} {x : ℝ} (hx : (labelOf s).represents x) :
    intPoly s.2.1 ≠ 0 := by
  intro h
  apply hx.2.1
  simp [labelOf,h]

private theorem lift_zero (p : ℤ[X]) (x : ℝ) :
    (p.map (algebraMap ℤ ℂ)).eval (x:ℂ) = 0 ↔ (p.map (algebraMap ℤ ℝ)).eval x = 0 := by
  rw [IsScalarTower.algebraMap_eq ℤ ℝ ℂ,← Polynomial.map_map,eval_map]
  change eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ x) _ = 0 ↔ _
  rw [eval₂_at_apply,map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]

private theorem intervalForProduct_spec {s t : Summand} {x y : ℝ}
    (hx : (labelOf s).represents x) (hy : (labelOf t).represents y) (k : ℕ)
    {p : List ℤ} (hp : intPoly p ≠ 0) (hz : ((intPoly p).map (algebraMap ℤ ℝ)).eval (x*y^k) = 0) :
    (labelOf (intervalForProduct s t k p)).represents (x*y^k) := by
  have hs : poly (asRat p) ≠ 0 := by
    rw [← cast_intPoly]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℝ)).mpr hp
  have hr : ((intPoly (simpleList p)).map (algebraMap ℤ ℝ)).eval (x*y^k) = 0 := by
    rw [← lift_zero,simpleList_roots,lift_zero]
    exact hz
  have he := pairMid_error hx hy k (sepBits p)
  have hb : sepBits p = Newton.sigma0 (intPoly (simpleList p)).natDegree (bits (simpleList p)) :=
    by rw [sepBits,deg_asRat]
  rw [hb] at he
  have h := PolePrecision.represents_of_separable (simpleList_separable hs)
    (bits_bound _) hr he
  rw [← hb] at h
  exact h

def productLabel (s t : Summand) (k : ℕ) :=
  intervalForProduct s t k (productList s.2.1 t.2.1 k)

theorem productLabel_spec {s t : Summand} {x y : ℝ}
    (hx : (labelOf s).represents x) (hy : (labelOf t).represents y) (k : ℕ) :
    (labelOf (productLabel s t k)).represents (x*y^k) := by
  obtain ⟨hp,_,hz⟩ := productList_spec _ _ k (labelled_nonzero hx) (labelled_nonzero hy)
  exact intervalForProduct_spec hx hy k hp (hz _ _ hx.2.2.2.1 hy.2.2.2.1)

end PlanarHgas.DenseRat
