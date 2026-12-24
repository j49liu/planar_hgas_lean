import PlanarHgas.SampleLabel
import PlanarHgas.UpperTerms
import PlanarHgas.IntegralDegree
import PlanarHgas.DenseHermite

/-! The reverse map of Theorem 7.6, on decoded lists. -/
namespace PlanarHgas.Subdivision
open Polynomial DenseRat Newton

def simpleTerms (a d : List ℤ) :=
  upperTerms (residueTerm a d) (samples d (precision a d))

variable {a d : List ℤ}

theorem simpleTerms_spec (hv : (pair (a,d)).valid)
    (hs : ((intPoly d).map (algebraMap ℤ ℂ)).Separable) :
    ∃ x, (algInput 0 (simpleTerms a d)).hasValue x ∧
      (pair (a,d)).value = -2 * Real.pi * x ∧
      2 * (simpleTerms a d).length = (intPoly d).natDegree := by
  let β (z : ℂ) := (residue (intPoly a) (intPoly d) z).im
  let s := poles (intPoly d)
  obtain ⟨e,he⟩ := samples_spec hs (precision a d)
  obtain ⟨hval,hlen⟩ := upperTerms_equiv (residueTerm a d) (fun _ => rfl)
    β _ s e (fun i => residueTerm_spec hv hs (e i).property (he i))
  have hd := (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℂ)).mp hs.ne_zero
  refine ⟨_,hval,?_,?_⟩
  · rw [(simple_poles_integral hv hs).2,upperSum,Complex.im_sum]
    rfl
  · rw [simpleTerms,hlen,← half_poles hd hv.2,poles_card hs]

end PlanarHgas.Subdivision

namespace PlanarHgas.DenseRat
open Subdivision

def integralTerms (a d : List ℤ) :=
  if validPair a d then
    let r := hermite a d
    simpleTerms r.1 r.2
  else []

theorem integralTerms_valid {a d : List ℤ} (hv : (pair (a,d)).valid) :
    ∃ x, (algInput 0 (integralTerms a d)).hasValue x ∧
      (pair (a,d)).value = -2 * Real.pi * x ∧
      2 * (integralTerms a d).length ≤ (intPoly d).natDegree := by
  obtain ⟨hr,he,hs,hd⟩ := hermite_spec a d hv
  let r := hermite a d
  obtain ⟨x,hx,hj,hn⟩ := simpleTerms_spec (a := r.1) (d := r.2) hr hs
  rw [integralTerms,if_pos ((validPair_spec _ _).mpr hv)]
  exact ⟨x,hx,he.symm.trans hj,hn.le.trans hd⟩

theorem integralTerms_spec (a d : List ℤ) :
    (pair (a,d)).accepts ↔ (algInput 0 (integralTerms a d)).accepts := by
  by_cases hv : (pair (a,d)).valid
  · obtain ⟨_,hx,hj,_⟩ := integralTerms_valid hv
    rw [AlgSum.accepts_iff hx,IntegralInput.accepts,and_iff_right hv,hj,neg_mul,neg_mul,neg_pos]
    have hp := mul_pos zero_lt_two Real.pi_pos
    exact ⟨fun h => neg_of_mul_neg_right h hp.le,mul_neg_of_pos_of_neg hp⟩
  · rw [integralTerms,if_neg (mt (validPair_spec _ _).mp hv)]
    simp [IntegralInput.accepts,hv,AlgSum.accepts,value_nil]

end PlanarHgas.DenseRat
