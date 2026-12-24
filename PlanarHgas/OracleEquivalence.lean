import PlanarHgas.OracleClassification
import PlanarHgas.OracleReverse
import PlanarHgas.ReportedBounds

/-! The clocked stack model and the typed relativized model give the
same languages at each counting level. The adaptive program compiled
from a stack graph has a uniform size bound over all oracles. -/

namespace PlanarHgas
open BitWords Slp.Emit BitModel

namespace Stack.Ask
variable {o : Word → Bool} {d : ℕ} {P Q : Word → Prop}

/-- Simulate every graph transition by one round and read the final
word from the first stack. -/
theorem Polytime.relative {f : Word → Word} (h : Polytime o f) : Relative o f := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨p,read,⟨q,hq⟩,hr,_,he⟩ := m.program
  have adv : Relative o (p.advance o) :=
    (Relative.fp p.update_fp).comp ((Relative.fp FP.id).pair (Relative.query.pre p.ask_fp))
  apply ((Relative.iterate p.clock (.fp p.start_fp)
    (adv.pre FP.id.snd) q (hq o)).post hr).congr
  intro w
  change read (p.config o w (p.rounds w)) = _
  rw [he,(hm w).2]
  rfl

theorem polytime_iff {f : Word → Word} : Polytime o f ↔ Relative o f :=
  ⟨Polytime.relative,Relative.polytime⟩

theorem decision_iff {f : Word → Bool} :
    Polytime o (fun w => [f w]) ↔ Relative o f :=
  ⟨fun h => (h.relative.post ((FP.id.getElem? (.const 0)).getD (.const false))).congr
    (fun _ => rfl),Relative.machine⟩

theorem Level.typed (h : Level d o) : OracleLevel d o := by
  induction h with
  | base hf =>
    exact .base (((hf.fp.getElem? (.const 0)).getD (.const false)).congr (fun _ => rfl))
  | @succ d a f k g _ hclock hg e ih =>
    obtain ⟨p,hp⟩ := hclock.fp.output
    have hk : BitModel.Small k := by
      refine ⟨hclock.fp.length.congr (fun _ => List.length_replicate),p,fun w => ?_⟩
      exact List.length_replicate.symm.le.trans ((length_le _).trans (hp w))
    exact .succ ih hk ((decision_iff.mp hg).pre PP.encode_fp) e

theorem level_iff : Level d o ↔ OracleLevel d o := ⟨Level.typed,OracleLevel.machine⟩

theorem timeWith_iff : TimeWith Q P ↔ BitModel.TimeWith Q P := by
  refine ⟨?_,BitModel.TimeWith.machine⟩
  rintro ⟨a,f,ha,hf,he⟩
  exact ⟨_,_,ha,decision_iff.mp hf,he⟩

theorem timeAt_iff : TimeAt d P ↔ BitModel.TimeAt d P := by
  refine ⟨?_,BitModel.TimeAt.machine⟩
  rintro ⟨a,f,ha,hf,he⟩
  exact ⟨_,⟨_,ha.typed,decision_iff.mp hf⟩,he⟩

theorem hierarchy_iff : Hierarchy P ↔ CountingHierarchy P := by
  refine ⟨?_,CountingHierarchy.machine⟩
  rintro ⟨d,a,ha,he⟩
  exact ⟨d,a,ha.typed,he⟩

theorem TimeWith.turing (h : TimeWith Q P) : TuringReduces P Q := by
  obtain ⟨a,f,ha,⟨m,hm⟩,he⟩ := h
  obtain ⟨p,read,hp,_,hr,hc⟩ := m.program
  refine ⟨p,hp,fun b hb w => ?_⟩
  have eq : b = a := funext fun w => Bool.eq_iff_iff.mpr ((hb w).trans (ha w).symm)
  subst b
  rw [OracleProgram.output,hr,hc,(hm w).2]
  exact he w

theorem turing_iff : TimeWith Q P ↔ TuringReduces P Q :=
  ⟨TimeWith.turing,fun h => h.timeWith.machine⟩

theorem Hierarchy.pspace (h : Hierarchy P) : Graph.PSPACE P :=
  (hierarchy_iff.mp h).pspace

theorem counting_chain :
    (TimeWith posSLP hgas ∧ TimeWith posSLP intsign) ∧
    (∀ L, TimeWith posSLP L → TimeAt 3 L) ∧
    (∀ L, TimeAt 3 L → Hierarchy L) ∧
    (∀ L, Hierarchy L → Graph.PSPACE L) :=
  ⟨⟨BitModel.counting_chain.1.1.machine,BitModel.counting_chain.1.2.machine⟩,
    fun _ h => ((timeWith_iff.mp h).simulate BitModel.posSLP_three).machine,
    fun _ h => (timeAt_iff.mp h).counting.machine,fun _ h => h.pspace⟩

end Stack.Ask

theorem BitModel.TimeWith.turing {Q P : Word → Prop} (h : BitModel.TimeWith Q P) :
    TuringReduces P Q := h.machine.turing

theorem BitModel.timeWith_iff_turing {Q P : Word → Prop} :
    BitModel.TimeWith Q P ↔ TuringReduces P Q :=
  ⟨BitModel.TimeWith.turing,TuringReduces.timeWith⟩

end PlanarHgas
