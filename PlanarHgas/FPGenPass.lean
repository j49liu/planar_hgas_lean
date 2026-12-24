import PlanarHgas.FPGenerator

/-! A generator loop evaluates the body once per key from right to left.
Each step sees previous entries and the working registers. -/

namespace PlanarHgas.BitModel.Builder
open Polynomial
variable {A B D E : Type} [Width A] [Width B] [Width D] [Width E]
  [Frame A] [Frame B] [Frame D] [Frame E]

def pass (f : A × B × List D × E → Gen (D × E)) (x : A) (z : E) :
    List B → Gen (List D × E)
  | [] => pure ([],z)
  | b::bs => do
    let u ← pass f x z bs
    let v ← f (x,b,u)
    pure (v.1::u.1,v.2)

variable {f : A × B × List D × E → Gen (D × E)}

private theorem pass_bound {q : ℕ[X]}
    (hq : ∀ {l w : ℕ} {x : A × B × List D × E} {s : Tape}, ok l (w+s.length) x →
      clean l w s → Tracks l w s (f x s) (q.eval l))
    {l w : ℕ} {s : Tape} {x : A} {z : E} {bs : List B} (hx : ok l (w+s.length) x)
    (hz : ok l (w+s.length) z) (hb : ok l (w+s.length) bs) (hs : clean l w s) :
    Tracks l w s (pass f x z bs s) (bs.length*q.eval l) ∧
      (pass f x z bs s).1.1.length = bs.length := by
  induction bs with
  | nil => exact ⟨⟨le_rfl,Nat.le_add_right _ _,hs,⟨Nat.zero_le _,fun _ h => (List.not_mem_nil h).elim⟩,hz⟩,rfl⟩
  | cons b bs ih =>
    have hlen : bs.length+1 ≤ l := hb.1
    obtain ⟨hu,he⟩ := ih ⟨by omega,fun a ha => hb.2 _ (List.mem_cons_of_mem b ha)⟩
    let u := pass f x z bs s
    have hl := Nat.add_le_add_left hu.grows w
    have hv := hq (x := (x,b,u.1))
      ⟨Frame.mono hx hl,Frame.mono (hb.2 _ List.mem_cons_self) hl,hu.val⟩ hu.tape
    have ho := Frame.mono hu.val (Nat.add_le_add_left hv.grows w)
    rw [pass,List.length_cons,Nat.succ_mul]
    refine ⟨⟨hu.grows.trans hv.grows,hv.cost.trans
      ((Nat.add_le_add_right hu.cost _).trans_eq (Nat.add_assoc ..)),hv.tape,?_,hv.val.2⟩,?_⟩
    · refine ⟨(congrArg Nat.succ he).le.trans hlen,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hv.val.1
      exact ho.1.2 _ ha
    · exact congrArg Nat.succ he

private theorem tracks_bits {l n : ℕ} {s : Tape} {b : A × Tape}
    {p : ℕ[X]} (hp : ∀ {l w} {x : A × Tape}, ok l w x → bits x ≤ p.eval (l+w))
    (hs : s.length ≤ l) (h : Tracks l l s b n) :
    bits b ≤ p.eval ((l+n)+(l+(l+n))) := by
  have hv : b.2.length ≤ l+n := h.cost.trans (Nat.add_le_add_right hs _)
  have hv' := Nat.add_le_add_left hv l
  apply hp
  exact ⟨Frame.wide (Frame.mono h.val hv') (Nat.le_add_right _ _),hv,
    fun g hg => Frame.wide (Frame.mono (h.tape g hg) hv') (Nat.le_add_right _ _)⟩

abbrev PassIn (A B E : Type) := A × List B × E
abbrev PassStep (A B D E : Type) := (PassIn A B E × Tape) × B × (List D × E) × Tape

private def advance (f : A × B × List D × E → Gen (D × E))
    (t : PassStep A B D E) : (List D × E) × Tape :=
  let u := t.2.2
  let v := f (t.1.1.1,t.2.1,u.1) u.2
  ((v.1.1::u.1.1,v.1.2),v.2)

private theorem advance_fp (hf : Build f) : FP (advance f) := by
  have hv := hf.fp.comp
    ((FP.id.fst.fst.fst.pair (FP.id.snd.fst.pair FP.id.snd.snd.fst)).pair FP.id.snd.snd.snd :
      FP (fun t : PassStep A B D E => ((t.1.1.1,t.2.1,t.2.2.1),t.2.2.2)))
  exact ((hv.fst.fst.cons FP.id.snd.snd.fst.fst).pair hv.fst.snd).pair hv.snd

omit [Width A] [Width B] [Width D] [Width E] [Frame A] [Frame B] [Frame D] [Frame E] in
private theorem advance_eq (f : A × B × List D × E → Gen (D × E))
    (t : PassIn A B E × Tape) (l : List B) :
    fold (advance f) t (([],t.1.2.2),t.2) l = pass f t.1.1 t.1.2.2 l t.2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change advance f (t,b,fold (advance f) t (([],t.1.2.2),t.2) l) = _
    rw [ih]
    rfl

theorem pass_build (hf : Build f) :
    Build (fun t : PassIn A B E => pass f t.1 t.2.2 t.2.1) := by
  obtain ⟨q,hq⟩ := hf.cost
  obtain ⟨p,hp⟩ := Frame.bound (A := (List D × E) × Tape)
  let n := X*q
  constructor
  · refine (FP.reduce FP.id.fst.snd.fst (((FP.const []).pair FP.id.fst.snd.snd).pair FP.id.snd)
      (advance_fp hf) (p.comp ((X+n)+(X+(X+n)))) ?_).congr (fun t => advance_eq f t _)
    intro t l hl
    rw [advance_eq,eval_comp]
    simp only [n,eval_add,eval_mul,eval_X]
    let k := bits t
    have hx : ok k (k+t.2.length) t.1 :=
      Frame.init (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hs : t.2.length ≤ k := (length_le _).trans (Nat.le_add_left _ _)
    have ht : clean k k t.2 := fun g hg =>
      Frame.init ((bits_mem hg).trans (Nat.le_add_left _ _))
        (((bits_mem hg).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _))
    have hv : ok k (k+t.2.length) l :=
      ⟨hl.length_le.trans hx.2.1.1,fun _ h => hx.2.1.2 _ (hl.subset h)⟩
    have hu := (pass_bound hq hx.1 hx.2.2 hv ht).1
    exact tracks_bits hp hs (n := k*q.eval k) ⟨hu.grows,
      hu.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv.1) _),hu.tape,hu.val⟩
  refine ⟨n,?_⟩
  intro l w x s hx hs
  have h := (pass_bound hq hx.1 hx.2.2 hx.2.1 hs).1
  rw [show n = X*q from rfl,eval_mul,eval_X]
  exact ⟨h.grows,h.cost.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ hx.2.1.1) _),h.tape,h.val⟩

end PlanarHgas.BitModel.Builder
