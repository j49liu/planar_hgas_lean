import PlanarHgas.IsolatingDisk
import PlanarHgas.MobiusIntegral
import PlanarHgas.MobiusPolynomial
import PlanarHgas.IntegralSum

/-! The rational integral of a single algebraic root. -/
namespace PlanarHgas
open Polynomial MeasureTheory

/-- A disk containing a single simple real root gives the rational
integrand in Theorem 7.6, with the claimed degree and sign. -/
theorem root_polynomials {x : ℝ} {p : ℚ[X]} {u v : ℚ}
    (hp : p ≠ 0) (hs : p.Separable) (hx : (p.map (algebraMap ℚ ℂ)).eval (x : ℂ) = 0)
    (hu : (u : ℝ) < x) (hv : x < (v : ℝ)) (hpv : p.eval v ≠ 0)
    (h : ∀ z ∈ (p.map (algebraMap ℚ ℂ)).roots, z ≠ (x : ℂ) → diskTest u v z < 0) :
    ∃ A D : ℚ[X], D.natDegree = 2 * p.natDegree + 4 ∧
      A.natDegree ≤ 2 * p.natDegree + 2 ∧
      (∀ t : ℝ, 0 < (D.map (algebraMap ℚ ℝ)).eval t) ∧
      (∫ t : ℝ, (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t) =
        Real.pi * (2 * x / ((v : ℝ) - u)) := by
  have hv' : (p.map (algebraMap ℚ ℂ)).eval (↑(v : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ratCast, eval_map]
    change p.eval₂ (algebraMap ℚ ℂ) (algebraMap ℚ ℂ v) ≠ 0
    rw [eval₂_at_apply]
    exact (_root_.map_ne_zero (algebraMap ℚ ℂ)).mpr hpv
  obtain ⟨hne, hi⟩ := root_integral (Polynomial.map_ne_zero hp) hs.map hv' hx hu hv h
  unfold circlePoint at hne
  simp only [Complex.ofReal_ratCast] at hne
  obtain ⟨A,D,hd,ha,hn,he⟩ := mobius_polynomials p u v hp hpv hne
  have hgap : (A.map (algebraMap ℚ ℝ)).natDegree + 2 ≤ (D.map (algebraMap ℚ ℝ)).natDegree := by
    rw [natDegree_map, natDegree_map]
    omega
  have hint := (intsign_field (Or.inr hgap) (fun t => (hn t).ne')).2.1
  refine ⟨A,D,hd,ha,hn,?_⟩
  have eq (t : ℝ) : (A.map (algebraMap ℚ ℝ)).eval t / (D.map (algebraMap ℚ ℝ)).eval t =
      (rootKernel (p.map (algebraMap ℚ ℂ)) u v t).re := by
    simpa only [rootKernel, circlePoint, Complex.ofReal_ratCast] using he t
  simp_rw [eq] at hint ⊢
  exact hi.realPart hint

theorem algebraic_realized_within {x : ℝ} (hx : IsAlgebraic ℚ x) :
    RealizedWithin x (2 * (minpoly ℚ x).natDegree + 4) := by
  let p := minpoly ℚ x
  have hp : p ≠ 0 := minpoly.ne_zero hx.isIntegral
  have hs : p.Separable := (minpoly.irreducible hx.isIntegral).separable
  have he : (p.map (algebraMap ℚ ℂ)).eval (x : ℂ) = 0 := by
    change (Polynomial.map (algebraMap ℚ ℂ) _).eval (algebraMap ℝ ℂ x) = 0
    rw [eval_map_algebraMap, aeval_algebraMap_apply]
    unfold p
    rw [minpoly.aeval, map_zero]
  obtain ⟨u,v,hu,hv,_,hpv,h⟩ := isolating_disk hp he
  obtain ⟨A,D,hd,ha,hn,hi⟩ := root_polynomials hp hs he hu hv hpv h
  have H : RealizedWithin (2 * x / ((v : ℝ) - u)) (2 * p.natDegree + 4) :=
    ⟨A,D,hd.le,by omega,hn,hi⟩
  have e : (↑((v-u)/2 : ℚ) : ℝ) * (2 * x / ((v : ℝ) - u)) = x := by
    push_cast
    have hne := (sub_pos.mpr (hu.trans hv)).ne'
    field_simp
  have hm := H.rat_mul ((v-u)/2)
  rw [e] at hm
  exact hm

theorem algebraic_realized {x : ℝ} (hx : IsAlgebraic ℚ x) : Realized x :=
  (algebraic_realized_within hx).forget

end PlanarHgas
