import PlanarHgas.DTime

/-! Deterministic polynomial-time programs with one fixed binary oracle.
The only additional instruction queries one binary word and returns one
Boolean. A loop may adapt its queries to earlier answers. Its input
clock is polynomial, and every state has a polynomial bit bound.
At each PP level the input word and binary branch index are the inputs
of a deterministic program with the preceding level's oracle. -/

namespace PlanarHgas.BitModel
open BitWords Polynomial
open scoped Classical

inductive Relative (o : Word → Bool) : {A B : Type} → [Width A] → [Width B] → (A → B) → Prop
  | fp {A B} [Width A] [Width B] {f : A → B} (h : FP f) : Relative o f
  | query : Relative o o
  | comp {A B C} [Width A] [Width B] [Width C] {g : B → C} {f : A → B}
      (hg : Relative o g) (hf : Relative o f) : Relative o (fun a => g (f a))
  | pair {A B C} [Width A] [Width B] [Width C] {f : A → B} {g : A → C}
      (hf : Relative o f) (hg : Relative o g) : Relative o (fun a => (f a,g a))
  | iterate {A B} [Width A] [Width B] [HasFuel A]
      {n : A → ℕ} {z : A → B} {f : A × B → B}
      (hn : Small n) (hz : Relative o z) (hf : Relative o f) (q : ℕ[X])
      (hq : ∀ x k, k ≤ n x → bits ((fun y => f (x,y))^[k] (z x)) ≤ q.eval (bits x)) :
      Relative o (fun x => (fun y => f (x,y))^[n x] (z x))

variable {A B C : Type} [Width A] [Width B] [Width C] {f g : A → B}
  {a b : Word → Bool} {d : ℕ}

namespace Relative

theorem congr (h : Relative a f) (he : ∀ x, f x = g x) : Relative a g := funext he ▸ h

theorem pre {u : C → A} (h : Relative a f) (hu : FP u) : Relative a (fun c => f (u c)) :=
  h.comp (.fp hu)

theorem post {u : B → C} (h : Relative a f) (hu : FP u) : Relative a (fun x => u (f x)) :=
  (Relative.fp hu).comp h

theorem cond {e : A → Bool} (he : Relative a e) (hf : Relative a f) (hg : Relative a g) :
    Relative a (fun x => if e x then f x else g x) :=
  (he.pair (hf.pair hg)).post (FP.id.fst.cond FP.id.snd.fst FP.id.snd.snd)

theorem simulate (h : Relative a f) (ha : Relative b a) : Relative b f := by
  induction h with
  | fp h => exact .fp h
  | query => exact ha
  | comp _ _ ih ik => exact ih.comp ik
  | pair _ _ ih ik => exact ih.pair ik
  | iterate hn _ _ q hq ih ik => exact .iterate hn ih ik q hq

theorem left (h : Relative a f) (b : Word → Bool) : Relative (PP.join a b) f :=
  h.simulate (Relative.query.pre ((FP.const true).cons FP.id))

theorem right (h : Relative b f) (a : Word → Bool) : Relative (PP.join a b) f :=
  h.simulate (Relative.query.pre ((FP.const false).cons FP.id))

theorem eliminate (h : Relative a f) (ha : FP a) : FP f := by
  induction h with
  | fp h => exact h
  | query => exact ha
  | comp _ _ ih ik => exact ih.comp ik
  | pair _ _ ih ik => exact ih.pair ik
  | iterate hn _ _ q hq ih ik =>
    obtain ⟨p,hp⟩ := hn.bound
    exact FP.iterate hn.fp ih ik p q hp hq

end Relative

inductive OracleLevel : ℕ → (Word → Bool) → Prop
  | base {a : Word → Bool} (ha : FP a) : OracleLevel 0 a
  | succ {d : ℕ} {a b : Word → Bool} {k : Word → ℕ} {g : Word × ℕ → Bool}
      (ha : OracleLevel d a) (hk : Small k) (hg : Relative a g)
      (he : ∀ w, b w = true ↔ 2^k w < 2 * votes (2^k w) (fun i => g (w,i) = true)) :
      OracleLevel (d+1) b

namespace OracleLevel

private theorem head : FP (fun w : Word => w[0]?.getD false) :=
  (FP.id.getElem? (.const 0)).getD (.const false)

private theorem tail : FP (fun w : Word => w.drop 1) := FP.id.drop (.const 1)

private theorem split_clock {n m : Word → ℕ} (hn : Small n) (hm : Small m) :
    Small (fun w : Word => if w[0]?.getD false then n (w.drop 1) else m (w.drop 1)) := by
  obtain ⟨h,p,hp⟩ := hn.compFP tail
  obtain ⟨g,q,hq⟩ := hm.compFP tail
  refine ⟨head.cond h g,p+q,fun w => ?_⟩
  rw [eval_add]
  have := hp w
  have := hq w
  split <;> omega

/-- The first bit selects the branch program and its coin count.
Queries made by that program receive the same tag at the next level. -/
theorem join (ha : OracleLevel d a) (hb : OracleLevel d b) :
    OracleLevel d (PP.join a b) := by
  induction ha generalizing b with
  | base h =>
    cases hb with
    | base k => exact .base (head.cond (h.comp tail) (k.comp tail))
  | @succ d a b n f _ hn hf he ih =>
    cases hb with
    | @succ _ c w m g hc hm hg hd =>
      have ht : FP (fun t : Word × ℕ => (t.1.drop 1,t.2)) :=
        (tail.comp FP.id.fst).pair FP.id.snd
      have hv := Relative.cond (Relative.fp (head.comp FP.id.fst))
        ((hf.left c).pre ht) ((hg.right a).pre ht)
      refine .succ (ih hc) (split_clock hn hm) hv (fun x => ?_)
      cases hx : x[0]?.getD false <;> simp [PP.join,hx,he,hd]

theorem trivial (d : ℕ) : OracleLevel d (fun _ => false) := by
  induction d with
  | zero => exact .base (.const false)
  | succ d ih =>
    exact .succ ih (Small.const 0) (.fp (.const false)) (fun _ => by simp [votes])

theorem level_zero (h : OracleLevel 0 a) : FP a := by cases h; assumption

end OracleLevel

def OracleTime (d : ℕ) (f : A → B) : Prop :=
  ∃ o, OracleLevel d o ∧ Relative o f

theorem DTime.oracle (h : DTime d f) : OracleTime d f := by
  induction h with
  | fp h => exact ⟨_,OracleLevel.trivial _,.fp h⟩
  | comp _ _ ih ik =>
    obtain ⟨a,ha,hf⟩ := ih
    obtain ⟨b,hb,hg⟩ := ik
    exact ⟨_,ha.join hb,(hf.left b).comp (hg.right a)⟩
  | pair _ _ ih ik =>
    obtain ⟨a,ha,hf⟩ := ih
    obtain ⟨b,hb,hg⟩ := ik
    exact ⟨_,ha.join hb,(hf.left b).pair (hg.right a)⟩
  | iterate hn _ _ q hq ih ik =>
    obtain ⟨a,ha,hf⟩ := ih
    obtain ⟨b,hb,hg⟩ := ik
    exact ⟨_,ha.join hb,.iterate hn (hf.left b) (hg.right a) q hq⟩
  | @majority d A _ _ k g hk _ ih =>
    obtain ⟨o,ho,hg⟩ := ih
    obtain ⟨enc,dec,hen,hde,he⟩ := Codec.roundtrip (A := A)
    let r (w : Word) := decide
      (2^k (dec w) < 2 * votes (2^k (dec w)) (fun i => g (dec w,i) = true))
    have hr : OracleLevel (d+1) r :=
      .succ ho (hk.compFP hde) (hg.pre ((hde.comp FP.id.fst).pair FP.id.snd))
        (fun _ => by simp [r])
    exact ⟨r,hr,((Relative.query (o := r)).pre hen).congr (fun _ => by simp [r,he])⟩

theorem OracleTime.zero (h : OracleTime 0 f) : FP f := by
  obtain ⟨_,ha,hf⟩ := h
  exact hf.eliminate ha.level_zero

end PlanarHgas.BitModel
