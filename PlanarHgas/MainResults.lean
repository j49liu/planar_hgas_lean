import PlanarHgas.LocalAttraction
import PlanarHgas.StackClassification
import PlanarHgas.DClassification
import PlanarHgas.FOAddresses
import PlanarHgas.FOEvaluation
import PlanarHgas.CircuitClassification
import PlanarHgas.CircuitQuasi

/-! Main results of Section 1 in the order of the manuscript.
The variable-degree statements use bare input words on binary stacks.
Fixed-degree languages use uniformly padded coefficient blocks. -/
namespace PlanarHgas.Main
open BitWords Slp.Emit Stack.Graph Circuits

theorem variable_degree :
    Equivalent hgas hls ∧ Equivalent hls intsign ∧ Equivalent intsign algsum ∧
    ManyOne ssr algsum ∧ ManyOne algsum posSLP ∧
    BitModel.TimeAt 3 hgas ∧ BitModel.TimeAt 3 hls := by
  obtain ⟨hi,_,_,hl⟩ := equivalences
  have ha := algsum_equivalences.1
  exact ⟨hl,⟨hl.2.trans hi.1,hi.2.trans hl.1⟩,⟨ha.2,ha.1⟩,
    algebraic_bounds.1,algebraic_bounds.2.1,BitModel.hgas_three,BitModel.hls_three⟩

theorem centres : Decides centre := centre_inP

theorem fixed_odd {d : ℕ} (hd : Odd d) :
    FO.Relative.Complete (FixedField.hgas d) ∧ ¬ AC0 (FixedField.hgas d) ∧
    FO.Relative.Complete (FixedField.hls d) ∧ ¬ AC0 (FixedField.hls d) ∧
    FO.Relative.Complete (FixedField.centre d) ∧ ¬ AC0 (FixedField.centre d) :=
  ⟨FO.Relative.gas_complete hd,(gas_classification hd).2.2,
    FO.Relative.hls_complete hd.pos,(hls_classification hd.pos).2.2,
    FO.Relative.centre_complete hd,(centre_classification hd).2.2⟩

theorem fixed_even {d : ℕ} (hd : 0 < d) (he : Even d) :
    (∀ w, ¬ FixedField.hgas d w) ∧ (∀ w, ¬ FixedField.centre d w) ∧
    FO.Relative.Complete (FixedField.hls d) ∧ ¬ AC0 (FixedField.hls d) := by
  refine ⟨?_,FixedField.even_not_centre hd he,FO.Relative.hls_complete hd,
    (hls_classification hd).2.2⟩
  rintro w ⟨a,b,_,hg⟩
  exact dense_even_not_gas hd he _ _ hg

theorem fixed_time (d : ℕ) :
    Decides (FixedField.hgas d) ∧ Decides (FixedField.hls d) ∧
    Decides (FixedField.centre d) :=
  ⟨(FO.gas_inP d).machine.graph,(FO.hls_inP d).machine.graph,
    (FO.centre_inP d).machine.graph⟩

theorem weighted :
    Equivalent qhgas algsum ∧
    (∀ p q, Odd p → Odd q → p.Coprime q → Equivalent (qhgasAt p q) algsum) ∧
    Decides (fun w => ∃ h, readQuasi w = some h ∧ (Even h.val.p ∨ Even h.val.q) ∧ h.val.gas) ∧
    ∀ p q δ, FO.Relative.Uniform FixedField.majority (FixedQuasi.qhgas p q δ) := by
  have ha := algsum_equivalences.2.1
  exact ⟨⟨ha.2,ha.1⟩,fun _ _ hp hq hc => (odd_weights hp hq hc).1,
    even_weights,FO.Relative.qhgas_uniform⟩

theorem weighted_complete {p q δ n : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q)
    (he : p+q+δ = p*q*n) (hn : Even n) : FO.Relative.Complete (FixedQuasi.qhgas p q δ) :=
  FO.Relative.qhgas_complete hp hq hc he hn

end PlanarHgas.Main
