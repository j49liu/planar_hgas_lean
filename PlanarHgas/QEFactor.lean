import PlanarHgas.QEComplex
import PlanarHgas.QEProjection
import PlanarHgas.FactorTests

/-!
# The factorisation witness as a finite family of sign tests

The condition on the imaginary parts of all roots uses one complex
projection. The rest of the witness consists of coefficient identities,
degree tests and a sign test at a specified coefficient.
-/

namespace PlanarHgas.QE
open Polynomial Sturm
noncomputable section

variable {A B : Type} {R : Subring (A → ℝ)} {S : Subring (B → ℝ)}

theorem CFamily.pullback {p : A → ℂ[X]} (hp : CFamily R p) (g : B → A)
    (hg : ∀ r : R, (fun b => r.val (g b)) ∈ S) : CFamily S (fun b => p (g b)) := by
  obtain ⟨n,hn⟩ := hp.bound
  exact ⟨⟨n,fun b => hn (g b)⟩,fun i =>
    ⟨(hp.coeff i).1.pullback g hg,(hp.coeff i).2.pullback g hg⟩⟩

theorem Projects.upper_roots (h : Projects) {p : A → ℂ[X]} (hp : CFamily R p) :
    Disc R (fun a => ∀ z ∈ (p a).roots, 0 < z.im) := by
  have hq : CFamily (extendComplex R) (fun a => p a.1) :=
    hp.pullback Prod.fst (fun r => extendComplex_fst r.property)
  have hz : CRegular (extendComplex R) Prod.snd :=
    ⟨.of_mem (extendComplex_re R),.of_mem (extendComplex_im R)⟩
  have hm : Disc (extendComplex R) (fun a => a.2 ∈ (p a.1).roots) :=
    ((hq.isZero.map Not).zip (hq.eval hz).eqZero And).congr
      (fun a => propext mem_roots'.symm)
  have hi := (hz.2.sign.map (· = 1)).congr
    (f' := fun a => 0 < a.2.im) (fun _ => propext (positive_iff _).symm)
  exact h.forall_complex (hm.zip hi (fun r s => r → s))

variable {d : ℕ} {a b : A → Fin (d+1) → ℝ} {U W : A → ℂ[X]}

theorem chart_family (ha : ∀ i, Regular R (fun t => a t i)) :
    Family R (fun t => chartPoly d (a t)) := by
  refine ⟨⟨d,fun t => chartPoly_natDegree_le d (a t)⟩,fun k => ?_⟩
  simp only [chartPoly,finsetSum_coeff]
  exact Regular.sum Finset.univ (fun i t => (C (a t i) * X^i.val).coeff k)
    (fun i => ((Family.constant (ha i)).mul (Family.Xpow R i.val)).coeff k)

theorem chart_families (ha : ∀ i, Regular R (fun t => a t i))
    (hb : ∀ i, Regular R (fun t => b t i)) :
    Family R (fun t => polyA d (a t) (b t)) ∧
    Family R (fun t => polyB d (a t) (b t)) ∧
    Family R (fun t => polyD d (a t) (b t)) := by
  have hp := chart_family ha
  have hq := chart_family hb
  have hx := Family.variableX R
  have hB := hq.sub (hx.mul hp)
  exact ⟨hp.add (hx.mul hq),hB,((Family.one R).add (Family.Xpow R 2)).mul hB⟩

theorem Projects.factor_witness (h : Projects) (ha : ∀ i, Regular R (fun t => a t i))
    (hb : ∀ i, Regular R (fun t => b t i)) (hu : CFamily R U) (hw : CFamily R W) :
    Disc R (fun t => FactorWitness (a t) (b t) (U t) (W t)) := by
  let m := (d+3)/2
  obtain ⟨hA,_,hD⟩ := chart_families ha hb
  have hl := CFamily.constant (CRegular.ofReal hD.lead)
  have hd := hD.ofReal.eq (hl.mul (hu.mul hu.conjugate))
  have hn := hA.ofReal.eq (hl.mul ((hw.mul hu.conjugate).add (hw.conjugate.mul hu)))
  have hc := (hw.degree.map (· < m)).zip (hd.zip hn And) And
  have hr := (h.upper_roots hu).zip hc And
  exact hu.monic.zip ((hu.degree.map (· = m)).zip hr And) And

theorem disc_factorWitness (ha : ∀ i, Regular R (fun t => a t i))
    (hb : ∀ i, Regular R (fun t => b t i)) (hu : CFamily R U) (hw : CFamily R W) :
    Disc R (fun t => FactorWitness (a t) (b t) (U t) (W t)) :=
  projects.factor_witness ha hb hu hw

theorem regular_factorSign (ha : ∀ i, Regular R (fun t => a t i))
    (hb : ∀ i, Regular R (fun t => b t i)) (hw : CFamily R W) :
    Regular R (fun t => factorSign (a t) (b t) (W t)) := by
  obtain ⟨_,hB,_⟩ := chart_families ha hb
  have hp : Regular R (fun t => (polyB d (a t) (b t)).eval 0) :=
    (hB.coeff 0).congr (fun _ => coeff_zero_eq_eval_zero _)
  exact hp.mul (hw.coeff ((d+3)/2-1)).2

end
end PlanarHgas.QE
