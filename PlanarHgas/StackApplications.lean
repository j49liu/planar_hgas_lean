import PlanarHgas.StackControl
import PlanarHgas.BitClassification

/-! The variable-degree decision problems on bare binary words. All the
reductions have finite control and a fixed number of binary stacks.
The real feasibility target uses the gate equations of RealCertificate. -/
namespace PlanarHgas.Stack.Graph
open BitWords Slp.Emit Polynomial

def Equivalent (P Q : Word → Prop) := ManyOne P Q ∧ ManyOne Q P

theorem equivalences :
    Equivalent hgas intsign ∧ Equivalent hgas algsum ∧
    Equivalent hgas qhgas ∧ Equivalent hgas hls :=
  ⟨⟨BitModel.hgas_reduces_intsign.machine.graph,BitModel.intsign_reduces_hgas.machine.graph⟩,
   ⟨BitModel.hgas_reduces_algsum.machine.graph,BitModel.algsum_reduces_hgas.machine.graph⟩,
   ⟨BitModel.hgas_reduces_qhgas.machine.graph,BitModel.qhgas_reduces_hgas.machine.graph⟩,
   ⟨BitModel.hgas_reduces_hls.machine.graph,BitModel.hls_reduces_hgas.machine.graph⟩⟩

theorem algsum_equivalences :
    Equivalent algsum intsign ∧ Equivalent algsum qhgas ∧ Equivalent algsum hls :=
  ⟨⟨BitModel.algsum_reduces_intsign.machine.graph,BitModel.intsign_reduces_algsum.machine.graph⟩,
   ⟨BitModel.algsum_reduces_qhgas.machine.graph,BitModel.qhgas_reduces_algsum.machine.graph⟩,
   ⟨BitModel.algsum_reduces_hls.machine.graph,BitModel.hls_reduces_algsum.machine.graph⟩⟩

theorem odd_weights {p q : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) :
    Equivalent (qhgasAt p q) algsum ∧ ManyOne ssr (qhgasAt p q) :=
  ⟨⟨(BitModel.type_reduces_algsum p q).machine.graph,
     (BitModel.algsum_reduces_type hp hq hc).machine.graph⟩,
    (BitModel.ssr_reduces_type hp hq hc).machine.graph⟩

theorem even_weights :
    Decides (fun w => ∃ h, readQuasi w = some h ∧ (Even h.val.p ∨ Even h.val.q) ∧ h.val.gas) :=
  BitModel.even_quasi_inP.machine.graph

theorem alg_zero :
    Decides (fun w => ∃ s, readAlg w = some s ∧ (DenseRat.algInput s.1 s.2).hasValue 0) :=
  BitModel.algZero_inP.machine.graph

theorem integral_zero :
    Decides (fun w => ∃ p, readPair w = some p ∧ (DenseRat.pair p).valid ∧
      (DenseRat.pair p).value = 0) :=
  BitModel.integralZero_inP.machine.graph

theorem centre_inP : Decides centre := BitModel.centre_inP.machine.graph

theorem sign_bounds :
    ManyOne ssr hgas ∧ ManyOne hgas posSLP ∧ ManyOne hls posSLP ∧
    ManyOne qhgas posSLP ∧ Decides centre :=
  ⟨BitModel.ssr_reduces_hgas.machine.graph,BitModel.hgas_reduces_posSLP.machine.graph,
    BitModel.hls_reduces_posSLP.machine.graph,BitModel.qhgas_reduces_posSLP.machine.graph,
    centre_inP⟩

theorem algebraic_bounds :
    ManyOne ssr algsum ∧ ManyOne algsum posSLP ∧ ManyOne intsign posSLP :=
  ⟨BitModel.ssr_reduces.machine.graph,BitModel.algsum_reduces_posSLP.machine.graph,
    BitModel.intsign_reduces_posSLP.machine.graph⟩

def RealBoth (P : Word → Prop) :=
  ManyOne P RealCertificate.accepts ∧ ManyOne (fun w => ¬P w) RealCertificate.accepts

theorem real_both {P : Word → Prop} (h : BitModel.Reduces P posSLP) : RealBoth P := by
  obtain ⟨hp,hn⟩ := BitModel.real_both h
  exact ⟨hp.machine.graph,hn.machine.graph⟩

theorem real_bounds :
    RealBoth hgas ∧ RealBoth hls ∧ RealBoth qhgas ∧ RealBoth algsum ∧ RealBoth intsign :=
  ⟨real_both BitModel.hgas_reduces_posSLP,real_both BitModel.hls_reduces_posSLP,
    real_both BitModel.qhgas_reduces_posSLP,real_both BitModel.algsum_reduces_posSLP,
    real_both BitModel.intsign_reduces_posSLP⟩

theorem separation_consequences {q : ℕ[X]} (hq : Separated q) :
    Decides algsum ∧ Decides hgas ∧ Decides hls ∧ Decides intsign ∧ Decides qhgas ∧ Decides ssr := by
  have ha := BitModel.conditional_inP hq
  obtain ⟨hg,hi,hw,hs⟩ := BitModel.separation_consequences hq
  exact ⟨ha.machine.graph,hg.machine.graph,(BitModel.hls_inP_iff_algsum.mpr ha).machine.graph,
    hi.machine.graph,hw.machine.graph,hs.machine.graph⟩

end PlanarHgas.Stack.Graph
