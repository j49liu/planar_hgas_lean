import PlanarHgas.PPEmbed
import PlanarHgas.StackSimulation

/-! A machine formulation of the counting upper bounds. At a PP step
a stack program prints the number of random bits in unary. Branch j
receives the input and its binary index in a framed word. Two queries
to one lower-level language suffice. The final machine also receives
the two reply bits. -/
namespace PlanarHgas.BitModel.PP
open BitWords Stack Slp.Emit

structure MachineRound where
  coins : Word → ℕ
  first : Word → Word
  second : Word → Word
  finish : Word → Bool
  clock : Polytime (fun w => List.replicate (coins w) false)
  first_time : Polytime first
  second_time : Polytime second
  finish_time : Polytime (fun w => [finish w])

def MachineRound.accepts (p : MachineRound) (a : Word → Bool) (x : Word) :=
  2^(p.coins x) < 2 * votes (2^(p.coins x)) (fun j =>
    let u := encode (x,j)
    p.finish (a (p.first u) :: a (p.second u) :: u) = true)

inductive MachineLevel : ℕ → (Word → Bool) → Prop
  | base {f} (h : Polytime (fun w => [f w])) : MachineLevel 0 f
  | succ {d a f} (p : MachineRound) (h : MachineLevel d a)
      (e : ∀ x, f x = true ↔ p.accepts a x) : MachineLevel (d+1) f

def Hierarchy (P : Word → Prop) : Prop :=
  ∃ (d : ℕ) (a : Word → Bool), MachineLevel d a ∧ ∀ w, a w = true ↔ P w

def parse (w : Word) : Transcript :=
  (decode (w.drop 2),w[0]?.getD false,w[1]?.getD false)

theorem parse_fp : FP parse :=
  (decode_fp.comp (FP.id.drop (.const 2))).pair
    (((FP.id.getElem? (.const 0)).getD (.const false)).pair
      ((FP.id.getElem? (.const 1)).getD (.const false)))

def Round.compile (p : Round) : MachineRound where
  coins := p.coins
  first w := p.first (decode w)
  second w := p.second (decode w)
  finish w := p.finish (parse w)
  clock := by
    obtain ⟨q,h⟩ := p.bound.bound
    exact (p.bound.fp.replicate (.const false) q h).polytime
  first_time := (p.first_fp.comp decode_fp).polytime
  second_time := (p.second_fp.comp decode_fp).polytime
  finish_time := (p.finish_fp.comp parse_fp).raw.program

theorem Level.machine {d a} (h : Level d a) : MachineLevel d a := by
  induction h with
  | base h => exact .base h.raw.program
  | succ p _ e ih =>
    refine .succ p.compile ih (fun w => ?_)
    simp [e,MachineRound.accepts,Round.compile,Round.accepts,parse,decode_encode]

theorem hierarchy_of_CH {P : Word → Prop} (h : CH P) : Hierarchy P := by
  obtain ⟨_,_,ha,e⟩ := counts_of_CH h
  exact ⟨_,_,ha.machine,e⟩

theorem posSLP_hierarchy : Hierarchy posSLP := hierarchy_of_CH posSLP_CH

theorem algsum_hierarchy : Hierarchy algsum := hierarchy_of_CH algsum_CH

theorem intsign_hierarchy : Hierarchy intsign := hierarchy_of_CH intsign_CH

theorem ssr_hierarchy : Hierarchy ssr := hierarchy_of_CH ssr_CH

theorem hgas_hierarchy : Hierarchy hgas := hierarchy_of_CH hgas_CH

theorem hls_hierarchy : Hierarchy hls := hierarchy_of_CH hls_CH

theorem centre_hierarchy : Hierarchy centre := hierarchy_of_CH centre_CH

theorem qhgas_hierarchy : Hierarchy qhgas := hierarchy_of_CH qhgas_CH

theorem type_hierarchy (p q : ℕ) : Hierarchy (qhgasAt p q) := hierarchy_of_CH (type_CH p q)

end PlanarHgas.BitModel.PP
