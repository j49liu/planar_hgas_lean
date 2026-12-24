import PlanarHgas.DenseHermite
import PlanarHgas.HermiteResidue

/-!
# Hermite reduction for all proper fractions

The input to Lemma 6.2 may have real poles or only a one-degree gap.
The same list algorithm works in these cases and for constant nonzero denominators.
-/
namespace PlanarHgas.DenseRat

open Polynomial Filter Topology

private theorem proper_num {A D G B P R : ℝ[X]}
    (hA : A ≠ 0) (ha : A.degree < D.degree) (hd : D = G * B) (hg : G ≠ 0) (hb : B ≠ 0)
    (hp : P.degree < G.degree)
    (hid : A * G = (P.derivative * G - P * G.derivative) * B + R * G ^ 2) :
    R.degree < B.degree := by
  by_cases hr : R = 0
  · simp [hr,degree_eq_natDegree hb]
  have ha' := natDegree_lt_natDegree hA ha
  rw [hd,natDegree_mul hg hb] at ha'
  have hl : (A * G).natDegree ≤ A.natDegree + G.natDegree := natDegree_mul_le
  have ht : ((P.derivative * G - P * G.derivative) * B).natDegree <
      B.natDegree + 2 * G.natDegree := by
    by_cases hP : P = 0
    · simp only [hP,map_zero,zero_mul,sub_zero,natDegree_zero]
      omega
    have hlt := natDegree_lt_natDegree hP hp
    have hd' : (P.derivative * G - P * G.derivative).natDegree <
        G.natDegree + G.natDegree :=
      (natDegree_sub_le _ _).trans_lt (max_lt
        (natDegree_mul_le.trans_lt (by have := natDegree_derivative_le P; omega))
        (natDegree_mul_le.trans_lt (by have := natDegree_derivative_le G; omega)))
    exact natDegree_mul_le.trans_lt (by omega)
  have h := natDegree_sub_le (A * G) ((P.derivative * G - P * G.derivative) * B)
  rw [show A * G - (P.derivative * G - P * G.derivative) * B = R * G ^ 2 by
    rw [hid, add_sub_cancel_left], natDegree_mul hr (pow_ne_zero _ hg), natDegree_pow] at h
  exact degree_lt_degree (by omega)

private theorem reducedNum_proper (a d g b : List ℚ) (hd : poly d ≠ 0)
    (ha : (poly a).degree < (poly d).degree)
    (hfac : poly d = poly g * poly b) (hb : b = squarefreePart d) :
    ∃ P, Hermite.Reduction (poly a) (poly d) (poly g) (poly b) P (poly (reducedNum a g b)) := by
  by_cases hgap : poly a = 0 ∨ (poly a).natDegree + 2 ≤ (poly d).natDegree
  · exact reducedNum_spec a d g b hd hgap hfac hb
  subst b
  have hg := left_ne_zero_of_mul (hfac ▸ hd : poly g * poly (squarefreePart d) ≠ 0)
  have hs := separable_squarefreePart hd
  obtain ⟨n, hn⟩ := squarefreePart_cover hd
  have hgb : poly g ∣ poly (squarefreePart d) ^ n :=
    (show poly g ∣ poly d by rw [hfac]; exact dvd_mul_right _ _).trans hn
  obtain ⟨hp, hid⟩ := reducedNum_identity a g _ (fun h => hgap (.inl h)) hg hs.squarefree hgb
  exact ⟨_, hfac, ⟨n,hn⟩, hs, hp, proper_num (fun h => hgap (.inl h)) ha hfac hg hs.ne_zero hp hid,
    hid, fun h => (hgap h).elim⟩

/-- The executable integer lists satisfy the full cleared polynomial identity
of Lemma 6.2 for every proper input. -/
theorem hermite_proper {a d : List ℤ} (hd : intPoly d ≠ 0)
    (ha : (intPoly a).degree < (intPoly d).degree) :
    ∃ G P : ℂ[X], Hermite.Reduction ((intPoly a).map (algebraMap ℤ ℂ))
      ((intPoly d).map (algebraMap ℤ ℂ)) G ((intPoly (hermite a d).2).map (algebraMap ℤ ℂ))
      P ((intPoly (hermite a d).1).map (algebraMap ℤ ℂ)) := by
  let A := asRat a
  let D := asRat d
  let G := gcd D (deriv D)
  let B := squarefreePart D
  let R := scale (lc G) (reducedNum A G B)
  let U := scale (lc G) B
  have hi := FaithfulSMul.algebraMap_injective ℤ ℝ
  have hd0 : poly D ≠ 0 := by rw [← cast_intPoly]; exact (Polynomial.map_ne_zero_iff hi).mpr hd
  have ha0 : (poly A).degree < (poly D).degree := by
    rw [← cast_intPoly, ← cast_intPoly, degree_map_eq_of_injective hi,
      degree_map_eq_of_injective hi]
    exact ha
  have hfac : poly D = poly G * poly B := by
    rw [show G = gcd D (deriv D) from rfl, poly_gcd, poly_deriv]
    exact (gcd_mul_squarefreePart D).symm
  have hc : (lc G : ℝ) ≠ 0 := by
    rw [lc_eq, leadingCoeff_ne_zero]
    exact left_ne_zero_of_mul (hfac ▸ hd0 : poly G * poly B ≠ 0)
  obtain ⟨P,hr⟩ := reducedNum_proper A D G B hd0 ha0 hfac rfl
  obtain ⟨c,hc',hR,hU⟩ := clearPair_eq R U
  have H := (hr.rescale hc).rescale hc'.ne'
  rw [← poly_scale, ← poly_scale, ← hR, ← hU, ← cast_intPoly, ← cast_intPoly] at H
  have H' := H.map (algebraMap ℝ ℂ)
  simp only [IntegralInput.num, IntegralInput.den, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq ℤ ℝ ℂ] at H'
  exact ⟨_,_,H'⟩

/-- The principal parts agree at order one, including when the coefficient
is zero. The remaining terms have orders two and higher. -/
theorem hermite_residues {a d : List ℤ} (hd : intPoly d ≠ 0)
    (ha : (intPoly a).degree < (intPoly d).degree) :
    let A := (intPoly a).map (algebraMap ℤ ℂ)
    let D := (intPoly d).map (algebraMap ℤ ℂ)
    let R := (intPoly (hermite a d).1).map (algebraMap ℤ ℂ)
    let B := (intPoly (hermite a d).2).map (algebraMap ℤ ℂ)
    B.Separable ∧ R.degree < B.degree ∧
    (∀ z : ℂ, B.eval z = 0 ↔ D.eval z = 0) ∧
    ∀ z : ℂ, D.eval z = 0 →
      let c := R.eval z / B.derivative.eval z
      ∃ (m : ℕ) (v : ℕ → ℂ) (f g : ℂ → ℂ), AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
        ∀ᶠ t in 𝓝[≠] z,
          A.eval t / D.eval t = c / (t-z) +
            (∑ j ∈ Finset.range m, v j / (t-z)^(j+2)) + f t ∧
          R.eval t / B.eval t = c / (t-z) + g t := by
  intro A D R B
  obtain ⟨G,P,h⟩ := hermite_proper hd ha
  refine ⟨h.separable,h.proper,fun z => ?_,fun z hz => ⟨_,h.residue hz⟩⟩
  simpa only [Polynomial.map_id] using h.same_roots (RingHom.id ℂ) z

end PlanarHgas.DenseRat
