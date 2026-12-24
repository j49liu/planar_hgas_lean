import PlanarHgas.CHHierarchy
import PlanarHgas.FPReverseTaylor
import PlanarHgas.FPPack
import PlanarHgas.FPLogic

/-! Embedding finite counting formulas into iterated PP with a single
oracle per level. A branch uses just two nonadaptive queries and a
deterministic Boolean decision, all on binary inputs. -/
namespace PlanarHgas.BitModel.PP
open BitWords Polynomial

abbrev Branch := Word × ℕ
abbrev Transcript := Branch × Bool × Bool

structure Round where
  coins : Word → ℕ
  first : Branch → Word
  second : Branch → Word
  finish : Transcript → Bool
  bound : Small coins
  first_fp : FP first
  second_fp : FP second
  finish_fp : FP finish

namespace Round
def accepts (p : Round) (a : Word → Bool) (x : Word) : Prop :=
  2^(p.coins x) < 2 * votes (2^(p.coins x)) (fun j =>
    p.finish ((x,j),a (p.first (x,j)),a (p.second (x,j))) = true)

def deterministic (f g : Word → Word) (r : Bool × Bool → Bool)
    (hf : FP f) (hg : FP g) (hr : FP r) : Round :=
  ⟨fun _ => 0,fun t => f t.1,fun t => g t.1,fun t => r t.2,
    .const 0,hf.comp FP.id.fst,hg.comp FP.id.fst,hr.comp FP.id.snd⟩

theorem deterministic_iff {f g r} {hf : FP f} {hg : FP g} {hr : FP r}
    (a : Word → Bool) (x : Word) :
    (deterministic f g r hf hg hr).accepts a x ↔ r (a (f x),a (g x)) = true := by
  simp [accepts,deterministic,votes]
  split <;> simp_all

end Round

inductive Level : ℕ → (Word → Bool) → Prop
  | base {f} (h : FP f) : Level 0 f
  | succ {d a f} (p : Round) (h : Level d a) (e : ∀ x, f x = true ↔ p.accepts a x) :
      Level (d+1) f

def join (a b : Word → Bool) (w : Word) : Bool :=
  if w[0]?.getD false then a (w.drop 1) else b (w.drop 1)

theorem join_true (a b : Word → Bool) (w : Word) : join a b (true::w) = a w := rfl

theorem join_false (a b : Word → Bool) (w : Word) : join a b (false::w) = b w := rfl


private theorem tag_fp : FP (fun w : Word => w[0]?.getD false) :=
  (FP.id.getElem? (.const 0)).getD (.const false)

private theorem rest_fp : FP (fun w : Word => w.drop 1) := FP.id.drop (.const 1)

private theorem chooseBound {f g : Word → ℕ} (hf : Small f) (hg : Small g) :
    Small (fun w : Word => if w[0]?.getD false then f (w.drop 1) else g (w.drop 1)) := by
  obtain ⟨u,p,hp⟩ := hf.compFP rest_fp
  obtain ⟨v,q,hq⟩ := hg.compFP rest_fp
  refine ⟨tag_fp.cond u v,p+q,fun x => ?_⟩
  rw [eval_add]
  have h := hp x
  have k := hq x
  split <;> omega

private def dispatch (p q : Round) : Round where
  coins w := if w[0]?.getD false then p.coins (w.drop 1) else q.coins (w.drop 1)
  first t := if t.1[0]?.getD false then true :: p.first (t.1.drop 1,t.2)
    else false :: q.first (t.1.drop 1,t.2)
  second t := if t.1[0]?.getD false then true :: p.second (t.1.drop 1,t.2)
    else false :: q.second (t.1.drop 1,t.2)
  finish t := if t.1.1[0]?.getD false then p.finish ((t.1.1.drop 1,t.1.2),t.2)
    else q.finish ((t.1.1.drop 1,t.1.2),t.2)
  bound := chooseBound p.bound q.bound
  first_fp := (tag_fp.comp FP.id.fst).cond
    ((FP.const true).cons (p.first_fp.comp ((rest_fp.comp FP.id.fst).pair FP.id.snd)))
    ((FP.const false).cons (q.first_fp.comp ((rest_fp.comp FP.id.fst).pair FP.id.snd)))
  second_fp := (tag_fp.comp FP.id.fst).cond
    ((FP.const true).cons (p.second_fp.comp ((rest_fp.comp FP.id.fst).pair FP.id.snd)))
    ((FP.const false).cons (q.second_fp.comp ((rest_fp.comp FP.id.fst).pair FP.id.snd)))
  finish_fp := (tag_fp.comp FP.id.fst.fst).cond
    (p.finish_fp.comp (((rest_fp.comp FP.id.fst.fst).pair FP.id.fst.snd).pair FP.id.snd))
    (q.finish_fp.comp (((rest_fp.comp FP.id.fst.fst).pair FP.id.fst.snd).pair FP.id.snd))

variable {d e : ℕ} {a b : Word → Bool}

theorem Level.join (ha : Level d a) (hb : Level d b) : Level d (join a b) := by
  induction ha generalizing b with
  | base h =>
    cases hb with
    | base k => exact .base (tag_fp.cond (h.comp rest_fp) (k.comp rest_fp))
  | succ p _ h ih =>
    cases hb with
    | succ q k l =>
      refine .succ (dispatch p q) (ih k) (fun x => ?_)
      cases hx : x[0]?.getD false <;>
        simp [Round.accepts,dispatch,hx,h,l,PP.join]


theorem Level.mono (ha : Level d a) (hle : d ≤ e) : Level e a := by
  induction hle with
  | refl => exact ha
  | step _ ih =>
    exact .succ (.deterministic _ _ _ FP.id FP.id FP.id.fst) ih
      (fun w => by rw [Round.deterministic_iff])

theorem Level.compl (ha : Level d a) : Level (d+1) (fun w => !(a w)) :=
  .succ (.deterministic _ _ _ FP.id FP.id FP.id.fst.not) ha
    (fun w => by rw [Round.deterministic_iff])

theorem Level.inter (ha : Level d a) (hb : Level e b) :
    Level (max d e + 1) (fun w => a w && b w) := by
  have u : FP (fun w : Word => true::w) := (FP.const true).cons FP.id
  have v : FP (fun w : Word => false::w) := (FP.const false).cons FP.id
  have r : FP (fun t : Bool × Bool => t.1 && t.2) := FP.id.fst.and FP.id.snd
  have h := (ha.mono (le_max_left d e)).join (hb.mono (le_max_right d e))
  exact .succ (.deterministic _ _ _ u v r) h (fun _ => by rw [Round.deterministic_iff]; rfl)

end PlanarHgas.BitModel.PP
