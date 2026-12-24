import PlanarHgas.StackBits

/-!
# Ripple carry and borrow on binary stacks

The loop processes one position at a time. Each new bit goes at the
high end of the result. A final carry extends the sum. A final borrow
both identifies strict inequality and triggers truncation to zero.
-/
namespace PlanarHgas.Stack
open BitWords Polynomial

namespace Ripple

abbrev State := Word × Word × Bool × Word

def encode (s : State) : Word := pair s.1 (pair s.2.1 (pair [s.2.2.1] s.2.2.2))

def low (a b c : Bool) := xor (xor a b) c

def next (sub a b c : Bool) :=
  let d := xor sub a
  (d && b) || (d && c) || (b && c)

def advance (sub : Bool) (s : State) : State :=
  let a := s.1.headD false
  let b := s.2.1.headD false
  (s.1.tail,s.2.1.tail,next sub a b s.2.2.1,s.2.2.2 ++ [low a b s.2.2.1])

def start (t : Word × Word) : State := (t.1,t.2,false,[])

def run (sub : Bool) (t : Word × Word) (ticks : Word) :=
  ticks.foldr (fun _ s => advance sub s) (start t)

theorem size (sub : Bool) (t : Word × Word) (ticks : Word) :
    let s := run sub t ticks
    s.1.length = t.1.length - ticks.length ∧
    s.2.1.length = t.2.length - ticks.length ∧
    s.2.2.2.length = ticks.length := by
  induction ticks with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i w ih =>
    change (advance sub (run sub t w)).1.length = _ ∧ _
    simp only [run,List.foldr_cons,advance,List.length_tail,List.length_cons,
      List.length_append,List.length_nil] at ih ⊢
    omega

private theorem head_eq (w : Word) :
    magnitude w = 2 * magnitude w.tail + (w.headD false).toNat := by
  cases w with
  | nil => rfl
  | cons b w => exact magnitude_cons b w

private theorem low_add (a b c : Bool) :
    a.toNat + b.toNat + c.toNat =
      (low a b c).toNat + 2*(next false a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

private theorem low_sub (a b c : Bool) :
    a.toNat + 2*(next true a b c).toNat =
      b.toNat + c.toNat + (low a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

private def value (s : State) :=
  magnitude s.2.2.2 + 2^s.2.2.2.length * (magnitude s.1 + magnitude s.2.1 + s.2.2.1.toNat)

private theorem value_advance (s : State) : value (advance false s) = value s := by
  have h : magnitude s.1 + magnitude s.2.1 + s.2.2.1.toNat =
      (low (s.1.headD false) (s.2.1.headD false) s.2.2.1).toNat +
      2 * (magnitude s.1.tail + magnitude s.2.1.tail +
        (next false (s.1.headD false) (s.2.1.headD false) s.2.2.1).toNat) := by
    rw [head_eq s.1,head_eq s.2.1]
    have := low_add (s.1.headD false) (s.2.1.headD false) s.2.2.1
    omega
  simp only [value,advance,magnitude_push,List.length_append,List.length_cons,
    List.length_nil,pow_succ,h]
  ring

private def balanced (x y : ℕ) (s : State) : Prop :=
  x + 2^s.2.2.2.length * (magnitude s.2.1 + s.2.2.1.toNat) =
    y + magnitude s.2.2.2 + 2^s.2.2.2.length * magnitude s.1

private theorem balance_advance {x y : ℕ} {s : State} (h : balanced x y s) :
    balanced x y (advance true s) := by
  have hd : magnitude s.1 + 2*(magnitude s.2.1.tail +
      (next true (s.1.headD false) (s.2.1.headD false) s.2.2.1).toNat) =
      (magnitude s.2.1 + s.2.2.1.toNat) +
      (low (s.1.headD false) (s.2.1.headD false) s.2.2.1).toNat + 2*magnitude s.1.tail := by
    rw [head_eq s.1,head_eq s.2.1]
    have := low_sub (s.1.headD false) (s.2.1.headD false) s.2.2.1
    omega
  have he := congrArg (fun n => 2^s.2.2.2.length * n) hd
  simp only [balanced,advance,magnitude_push,List.length_append,List.length_cons,
    List.length_nil,pow_succ] at h ⊢
  simp only [mul_add,← mul_assoc] at h he ⊢
  omega

def finish (sub : Bool) (t : Word × Word) : State := run sub t (t.1 ++ t.2)

private theorem exhausted (sub : Bool) (t : Word × Word) :
    (finish sub t).1 = [] ∧ (finish sub t).2.1 = [] := by
  obtain ⟨hl,hr,_⟩ := size sub t (t.1 ++ t.2)
  simp only [finish,← List.length_eq_zero_iff,hl,hr,List.length_append]
  omega

theorem sum_spec (t : Word × Word) :
    let s := finish false t
    magnitude (s.2.2.2 ++ [s.2.2.1]) = magnitude t.1 + magnitude t.2 := by
  have h (w : Word) : value (run false t w) = magnitude t.1 + magnitude t.2 := by
    induction w with
    | nil => simp [run,value,start,show magnitude [] = 0 from rfl]
    | cons _ w ih => exact (value_advance (run false t w)).trans ih
  have he : value (finish false t) = magnitude t.1 + magnitude t.2 := h _
  obtain ⟨hl,hr⟩ := exhausted false t
  simpa [value,hl,hr,show magnitude [] = 0 from rfl,magnitude_push] using he

theorem sub_spec (t : Word × Word) :
    let s := finish true t
    s.2.2.1 = decide (magnitude t.1 < magnitude t.2) ∧
    (if s.2.2.1 then 0 else magnitude s.2.2.2) = magnitude t.1 - magnitude t.2 := by
  have h (w : Word) : balanced (magnitude t.1) (magnitude t.2) (run true t w) := by
    induction w with
    | nil => simp [run,balanced,start,show magnitude [] = 0 from rfl,add_comm]
    | cons _ w ih => exact balance_advance ih
  have he : balanced (magnitude t.1) (magnitude t.2) (finish true t) := h _
  obtain ⟨hl,hr⟩ := exhausted true t
  simp only [balanced,hl,hr,show magnitude [] = 0 from rfl,mul_zero,zero_add,add_zero] at he
  have hb := magnitude_bound (finish true t).2.2.2
  cases hc : (finish true t).2.2.1 <;> simp [hc] at he ⊢ <;> omega

def input (t : Word × Word) := pair t.1 t.2

theorem computes (sub : Bool) :
    Computes input (fun t => pair [(finish sub t).2.2.1] (finish sub t).2.2.2) := by
  have hv : Computes input (fun t => t.1 ++ t.2) :=
    (Computes.id (u := fun t : Word × Word => pair t.1 t.2)).fst.append Computes.id.snd
  have hz : Computes input (fun t => encode (start t)) :=
    (Computes.id (u := fun t : Word × Word => pair t.1 t.2)).fst.pair
      (Computes.id.snd.pair ((Computes.const [false]).pair (.const [])))
  let u := fun t : (Word × Word) × Bool × State =>
    pair (input t.1) (pair [t.2.1] (encode t.2.2))
  have hf : Computes u (fun t => encode (advance sub t.2.2)) := by
    unfold u encode
    have h := (Computes.id (u := fun t : (Word × Word) × Bool × State =>
      pair (input t.1) (pair [t.2.1] (pair t.2.2.1
        (pair t.2.2.2.1 (pair [t.2.2.2.2.1] t.2.2.2.2.2)))))).snd.snd
    have ha := h.fst.head
    have hb := h.snd.fst.head
    have hc := h.snd.snd.fst
    exact h.fst.tail.pair (h.snd.fst.tail.pair
      ((ha.ternaryBool hb hc (next sub)).pair
        (h.snd.snd.snd.append (ha.ternaryBool hb hc low))))
  have hs : Computes input (fun t => encode (finish sub t)) := by
    refine Computes.foldr (step := fun _ _ s => advance sub s) (enc := encode)
      (z := start) hv hz hf (C 3*X+C 4) ?_
    intro t w hw
    obtain ⟨hl,hr,hn⟩ := size sub t w
    change (encode (run sub t w)).length ≤ _
    have := hw.length_le
    simp only [encode,hl,hr,hn,length_pair,List.length_cons,List.length_nil,
      eval_add,eval_mul,eval_C,eval_X,input,List.length_append] at this ⊢
    omega
  unfold encode at hs
  exact hs.snd.snd

end Ripple

theorem nadd : Computes (fun t : ℕ × ℕ => pair t.1.bits t.2.bits)
    (fun t => (t.1+t.2).bits) := by
  have h := (Ripple.computes false).reindex (fun t : ℕ × ℕ => (t.1.bits,t.2.bits))
  apply ((h.snd.append h.fst).trans (number.reindex _)).congr
  intro t
  simp only [Ripple.sum_spec,magnitude_bits]

theorem nlt : Computes (fun t : ℕ × ℕ => pair t.1.bits t.2.bits)
    (fun t => [decide (t.1 < t.2)]) := by
  have h := (Ripple.computes true).reindex (fun t : ℕ × ℕ => (t.1.bits,t.2.bits))
  apply h.fst.congr
  intro t
  simpa only [magnitude_bits] using congrArg (fun b => [b]) (Ripple.sub_spec
    (t.1.bits,t.2.bits)).1

theorem nsub : Computes (fun t : ℕ × ℕ => pair t.1.bits t.2.bits)
    (fun t => (t.1-t.2).bits) := by
  have h := (Ripple.computes true).reindex (fun t : ℕ × ℕ => (t.1.bits,t.2.bits))
  apply (h.fst.cond (.const []) (h.snd.trans (number.reindex _))).congr
  intro t
  have he := congrArg Nat.bits (Ripple.sub_spec (t.1.bits,t.2.bits)).2
  simpa only [magnitude_bits,apply_ite Nat.bits,Nat.zero_bits] using he

namespace Computes
variable {A : Type} {u : A → Word} {f g : A → ℕ}

theorem nadd (hf : Computes u (fun a => (f a).bits)) (hg : Computes u (fun a => (g a).bits)) :
    Computes u (fun a => (f a + g a).bits) :=
  (hf.pair hg).trans (Stack.nadd.reindex (fun a => (f a,g a)))

theorem nsub (hf : Computes u (fun a => (f a).bits)) (hg : Computes u (fun a => (g a).bits)) :
    Computes u (fun a => (f a - g a).bits) :=
  (hf.pair hg).trans (Stack.nsub.reindex (fun a => (f a,g a)))

theorem nlt (hf : Computes u (fun a => (f a).bits)) (hg : Computes u (fun a => (g a).bits)) :
    Computes u (fun a => [decide (f a < g a)]) :=
  (hf.pair hg).trans (Stack.nlt.reindex (fun a => (f a,g a)))

end Computes
end PlanarHgas.Stack
