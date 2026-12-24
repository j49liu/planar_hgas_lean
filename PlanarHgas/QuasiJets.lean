import PlanarHgas.QuasiExample
import PlanarHgas.QuasiCubic

/-! Linear parts and ordinary degrees in the two weighted examples. -/

namespace PlanarHgas.Quasi

open Polynomial
noncomputable section

private theorem linear_part {F : Plane → Plane} (hd : DifferentiableAt ℝ F 0)
    {z w : Plane} (h : HasDerivAt (fun t : ℝ => F (t • z)) w 0) : fderiv ℝ F 0 z = w := by
  have hh : HasFDerivAt F (fderiv ℝ F 0) ((fun t : ℝ => t • z) 0) := by
    simpa using hd.hasFDerivAt
  have hz : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const z
  exact (hh.comp_hasDerivAt (f := fun t : ℝ => t • z) 0 hz).unique h

theorem nil_linear (a b x y : ℝ) :
    fderiv ℝ (field (nilP a) (nilQ b)) 0 (x,y) = (-y,0) := by
  apply linear_part (by unfold field nilP nilQ; fun_prop)
  have dx := (hasDerivAt_id' (0:ℝ)).mul_const x
  have dy := (hasDerivAt_id' (0:ℝ)).mul_const y
  have hp := dy.neg.fun_add ((dx.fun_pow 2).const_mul a)
  have hq := (dx.fun_pow 3).fun_add ((dx.const_mul b).fun_mul dy)
  simpa [field,nilP,nilQ] using hp.prodMk hq

theorem odd_linear (x y : ℝ) : fderiv ℝ (field oddP oddQ) 0 (x,y) = (y,0) := by
  apply linear_part (by unfold field oddP oddQ; fun_prop)
  have dx := (hasDerivAt_id' (0:ℝ)).mul_const x
  have dy := (hasDerivAt_id' (0:ℝ)).mul_const y
  have hq := (dx.fun_pow 5).neg.fun_sub ((dx.fun_pow 2).fun_mul dy)
  simpa [field,oddP,oddQ] using dy.prodMk hq

theorem nilpotent_linear_parts (a b : ℝ) :
    let f := fderiv ℝ (field (nilP a) (nilQ b)) 0
    let g := fderiv ℝ (field oddP oddQ) 0
    f ≠ 0 ∧ g ≠ 0 ∧ (∀ z, f (f z) = 0) ∧ (∀ z, g (g z) = 0) := by
  intro f g
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have e := nil_linear a b 0 1
    change f (0,1) = _ at e
    simpa [h] using congrArg Prod.fst e
  · intro h
    have e := odd_linear 0 1
    change g (0,1) = _ at e
    simpa [h] using congrArg Prod.fst e
  · rintro ⟨x,y⟩
    simp [f,nil_linear]
  · rintro ⟨x,y⟩
    simp [g,odd_linear]

theorem odd_matrix :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0,3;-1,-1]
    (∀ x y : ℝ, M.mulVec ![x,y] = ![oddReduction.G₁ x y,oddReduction.G₂ x y]) ∧
      M.trace = -1 ∧ M.det = 3 := by
  intro M
  refine ⟨?_,by norm_num [M,Matrix.trace_fin_two],by norm_num [M,Matrix.det_fin_two]⟩
  intro x y
  ext i
  fin_cases i <;>
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      (odd_reduced_field x y).1,(odd_reduced_field x y).2]
  ring

theorem pullback_linear : fderiv ℝ (field cubicPullP cubicPullQ) 0 = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  change fderiv ℝ (field cubicPullP cubicPullQ) 0 (x,y) = 0
  apply linear_part (by unfold field cubicPullP cubicPullQ; fun_prop)
  have dx := (hasDerivAt_id' (0:ℝ)).mul_const x
  have dy := (hasDerivAt_id' (0:ℝ)).mul_const y
  have ha := (dx.fun_pow 2).fun_mul (dy.fun_pow 3)
  have hb := dx.fun_mul (dy.fun_pow 6)
  have hc := dy.fun_pow 9
  have hp := (dy.fun_pow 2).fun_mul (((((dx.fun_pow 3).const_mul 4).fun_sub ha).fun_sub
    (hb.const_mul 6)).fun_sub hc)
  have hq := ((((dx.fun_pow 3).fun_add (ha.const_mul 4)).fun_add hb).fun_sub
    (hc.const_mul 6)).div_const 3
  simpa [field,cubicPullP,cubicPullQ,mul_assoc] using hp.prodMk hq

/-- Restricting to lines through zero detects the ordinary total degree.
Every restriction has degree at most eleven, and the vertical line attains it. -/
theorem pullback_degree :
    (∀ x y : ℝ, ∃ p q : ℝ[X], p.natDegree ≤ 11 ∧ q.natDegree ≤ 9 ∧
      ∀ t : ℝ, p.eval t = cubicPullP (t*x) (t*y) ∧ q.eval t = cubicPullQ (t*x) (t*y)) ∧
    ∃ p : ℝ[X], p.natDegree = 11 ∧ ∀ t : ℝ, p.eval t = cubicPullP 0 t := by
  constructor
  · intro x y
    let p : ℝ[X] := C (4*x^3*y^2)*X^5 - C (x^2*y^5)*X^7 - C (6*x*y^8)*X^9 - C (y^11)*X^11
    let q : ℝ[X] := C (x^3/3)*X^3 + C (4*x^2*y^3/3)*X^5 + C (x*y^6/3)*X^7 - C (2*y^9)*X^9
    refine ⟨p,q,?_,?_,?_⟩
    · unfold p
      compute_degree!
    · unfold q
      compute_degree!
    · intro t
      simp [p,q,cubicPullP,cubicPullQ]
      constructor <;> ring
  · refine ⟨-X^11,by simp,?_⟩
    intro t
    simp [cubicPullP]
    ring

end
end PlanarHgas.Quasi
