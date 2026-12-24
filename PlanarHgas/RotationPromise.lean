import PlanarHgas.StackClassification

/-! Section 10. An algorithm whose answer is guaranteed only on
rotating fields with nonzero turn integral suffices. All outputs
of the reduction satisfy the promise, even on malformed inputs. -/
namespace PlanarHgas.BitWords
open DenseRat GasInput

def NonzeroTurn (w : Word) : Prop :=
  ∃ h, readField w = some h ∧
    let P := dense h.1 (realCoeffs h.2.1)
    let Q := dense h.1 (realCoeffs h.2.2)
    (∀ θ, angular P Q θ ≠ 0) ∧ turnIntegral P Q ≠ 0

private theorem nonzero_output {b : ℚ} {ts : List Summand} {x : ℝ}
    (hv : (algInput b ts).hasValue x) (hne : x ≠ 0) :
    NonzeroTurn (algToGas (algBits b ts)) ∧
    (hls (algToGas (algBits b ts)) ↔ hgas (algToGas (algBits b ts))) := by
  have eq := (algToGas_weak hv).trans
    ((le_iff_lt_or_eq.trans (or_iff_left hne)).trans (AlgSum.accepts_iff hv).symm)
  refine ⟨?_,eq.trans ((algsum_algBits b ts).symm.trans (algToGas_spec _))⟩
  obtain ⟨ha,_,he,_⟩ := selectedIntegral_spec b ts
  generalize hp : algIntegral selectDisk b ts = p at *
  obtain ⟨a,d⟩ := p
  obtain ⟨_,ho,hr,ht,_⟩ := IntegralField.reduce_valid ha
  simp only [algToGas,algToIntegral,readAlg_algBits,hp,integralToGas,readPair_pairBits]
  refine ⟨IntegralField.reduce a d,readField_fieldBits ho.pos,hr,?_⟩
  rw [ht, he x hv]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) hne)

theorem algToHls_nonzero (w : Word) :
    NonzeroTurn (algToHls w) ∧ (hls (algToHls w) ↔ hgas (algToHls w)) := by
  have reject : NonzeroTurn unstable ∧ (hls unstable ↔ hgas unstable) :=
    nonzero_output ((value_nil 1 _).mpr rfl) (by norm_num)
  rw [algToHls]
  cases readAlg w with
  | none => exact reject
  | some s =>
    obtain ⟨b,ts⟩ := s
    dsimp only
    split
    · rename_i h
      obtain ⟨hc,hz⟩ := Bool.and_eq_true _ _ |>.mp h
      obtain ⟨x,hx⟩ := (checks_iff b ts).mp hc
      refine nonzero_output hx fun e => ?_
      have hz' := (TraceTest.isZero_spec b ts).mpr (e ▸ hx)
      simp [hz'] at hz
    · exact reject

end PlanarHgas.BitWords

namespace PlanarHgas.Stack.Graph
open BitWords

/-- The target may answer arbitrarily off the promise. -/
theorem reduces_nonzero_turn {L : Word → Prop}
    (h : ∀ w, NonzeroTurn w → (L w ↔ hgas w)) :
    ManyOne algsum L ∧ ManyOne hgas L ∧ ManyOne hls L ∧ ManyOne intsign L := by
  have ha : BitModel.Reduces algsum L := by
    refine ⟨algToHls,BitModel.algToHls_fp,fun w => ?_⟩
    obtain ⟨hp,he⟩ := algToHls_nonzero w
    exact (algToHls_spec w).trans (he.trans (h _ hp).symm)
  have hm := ha.machine.graph
  exact ⟨hm,equivalences.2.1.1.trans hm,algsum_equivalences.2.2.2.trans hm,
    algsum_equivalences.1.2.trans hm⟩

end PlanarHgas.Stack.Graph
