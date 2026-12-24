import PlanarHgas.StackApplications
import PlanarHgas.StackReverse

/-! Equivalence of the finite binary stack machine and the typed cost
model on words. All language statements include malformed inputs. -/
namespace PlanarHgas.Stack.Graph
open BitWords Slp.Emit

variable {P Q R : Word → Prop}

theorem polytime_iff {f : Word → Word} : Polytime f ↔ BitModel.FP f :=
  ⟨Polytime.fp,fun h => h.polytime.graph⟩

theorem decides_iff : Decides P ↔ BitModel.RunsInP P :=
  ⟨Decides.runsInP,fun h => h.machine.graph⟩

theorem manyOne_iff : ManyOne P Q ↔ BitModel.Reduces P Q :=
  ⟨ManyOne.reduces,fun h => h.machine.graph⟩

theorem equivalent_iff : Equivalent P Q ↔ BitModel.Equivalent P Q :=
  and_congr manyOne_iff manyOne_iff

theorem command_iff {f : Word → Word} : Stack.Polytime f ↔ Polytime f :=
  ⟨Stack.Polytime.graph,fun h => h.fp.polytime⟩

theorem ManyOne.trans (h : ManyOne P Q) (g : ManyOne Q R) : ManyOne P R :=
  (h.reduces.trans g.reduces).machine.graph

theorem ManyOne.inP (h : ManyOne P Q) (g : Decides Q) : Decides P :=
  (h.reduces.inP g.runsInP).machine.graph

theorem Equivalent.decides (h : Equivalent P Q) : Decides P ↔ Decides Q :=
  ⟨h.2.inP,h.1.inP⟩

theorem polynomial_time_equivalences :
    (Decides hgas ↔ Decides intsign) ∧ (Decides hgas ↔ Decides algsum) ∧
    (Decides hgas ↔ Decides qhgas) ∧ (Decides hgas ↔ Decides hls) := by
  obtain ⟨hi,ha,hq,hl⟩ := equivalences
  exact ⟨hi.decides,ha.decides,hq.decides,hl.decides⟩

theorem odd_weights_inP {p q : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) :
    Decides (qhgasAt p q) ↔ Decides algsum :=
  (odd_weights hp hq hc).1.decides

theorem hgas_consequences (h : Decides hgas) :
    Decides intsign ∧ Decides algsum ∧ Decides qhgas ∧ Decides hls ∧ Decides ssr := by
  obtain ⟨hi,ha,hq,hl⟩ := polynomial_time_equivalences
  exact ⟨hi.mp h,ha.mp h,hq.mp h,hl.mp h,sign_bounds.1.inP h⟩

theorem posSLP_consequences (h : Decides posSLP) :
    Decides hgas ∧ Decides intsign ∧ Decides algsum ∧ Decides qhgas ∧ Decides hls ∧ Decides ssr := by
  have hg := sign_bounds.2.1.inP h
  exact ⟨hg,hgas_consequences hg⟩

theorem real_of_posSLP (h : ManyOne P posSLP) : RealBoth P := real_both h.reduces

end PlanarHgas.Stack.Graph
