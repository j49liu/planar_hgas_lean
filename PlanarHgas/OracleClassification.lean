import PlanarHgas.OracleCompile
import PlanarHgas.DClassification

/-! Counting levels with clocked finite control. An ordinary binary stack
machine prints the number of random bits in unary. Each branch of the
strict majority test is an adaptive oracle stack machine. The input to a
branch is the framed pair of the word and its binary branch index. -/

namespace PlanarHgas
open BitWords Slp.Emit

namespace Stack.Ask

inductive Level : ℕ → (Word → Bool) → Prop
  | base {a : Word → Bool} (h : Graph.Polytime (fun w => [a w])) : Level 0 a
  | succ {d : ℕ} {a f : Word → Bool} {k : Word → ℕ} {g : Word → Bool}
      (ha : Level d a)
      (clock : Graph.Polytime (fun w => List.replicate (k w) false))
      (branch : Polytime a (fun w => [g w]))
      (e : ∀ w, f w = true ↔ 2^k w < 2 * BitModel.votes (2^k w)
        (fun i => g (BitModel.PP.encode (w,i)) = true)) :
      Level (d+1) f

def TimeWith (Q P : Word → Prop) :=
  ∃ a f : Word → Bool, (∀ w, a w = true ↔ Q w) ∧
    Polytime a (fun w => [f w]) ∧ ∀ w, f w = true ↔ P w

def TimeAt (d : ℕ) (P : Word → Prop) :=
  ∃ a f : Word → Bool, Level d a ∧
    Polytime a (fun w => [f w]) ∧ ∀ w, f w = true ↔ P w

def Hierarchy (P : Word → Prop) :=
  ∃ (d : ℕ) (a : Word → Bool), Level d a ∧ ∀ w, a w = true ↔ P w

end Stack.Ask

namespace BitModel
open Stack

variable {d : ℕ} {a : Word → Bool} {P Q : Word → Prop}

theorem OracleLevel.machine (h : OracleLevel d a) : Ask.Level d a := by
  induction h with
  | base hf => exact .base (Stack.Polytime.graph hf.raw.program)
  | succ _ hk hg e ih =>
    obtain ⟨p,hp⟩ := hk.bound
    have hc := (hk.fp.replicate (.const false) p hp).polytime.graph
    exact .succ ih hc (hg.pre PP.decode_fp).machine (fun w => by simp [e,PP.decode_encode])

theorem TimeWith.machine (h : TimeWith Q P) : Ask.TimeWith Q P := by
  obtain ⟨a,f,ha,hf,he⟩ := h
  exact ⟨a,f,ha,hf.machine,he⟩

theorem TimeAt.machine (h : TimeAt d P) : Ask.TimeAt d P := by
  obtain ⟨f,⟨a,ha,hf⟩,he⟩ := h
  exact ⟨a,f,ha.machine,hf.machine,he⟩

theorem CountingHierarchy.machine (h : CountingHierarchy P) : Ask.Hierarchy P := by
  obtain ⟨d,a,ha,he⟩ := h
  exact ⟨d,a,ha.machine,he⟩

end BitModel

namespace Stack.Ask

theorem posSLP_three : TimeAt 3 posSLP := BitModel.posSLP_three.machine

theorem hgas_three : TimeAt 3 hgas := BitModel.hgas_three.machine

theorem intsign_three : TimeAt 3 intsign := BitModel.intsign_three.machine

end Stack.Ask
end PlanarHgas
