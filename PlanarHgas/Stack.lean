import PlanarHgas.BitNumbers
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Binary word programs with a polynomial bound on intermediate loop states.
The index type names the allowed inputs. A program reads only their encodings. -/
namespace PlanarHgas.Stack
open BitWords Polynomial

def pair (u v : Word) := frame u ++ v
def int (z : ℤ) : Word := decide (z < 0) :: z.natAbs.bits
def rat (q : ℚ) := pair (int q.num) q.den.bits

@[simp] theorem length_pair (u v : Word) : (pair u v).length = 2*u.length+1+v.length := by
  simp [pair,length_frame]

@[simp] theorem length_int (z : ℤ) : (int z).length = z.natAbs.size+1 := by
  simp [int,Nat.size_eq_bits_len]

inductive Computes : {A : Type} → (A → Word) → (A → Word) → Prop
  | id {A : Type} {u : A → Word} : Computes u u
  | const {A : Type} {u : A → Word} (w : Word) : Computes u (fun _ => w)
  | reindex {A B : Type} {u v : A → Word} (h : Computes u v) (f : B → A) :
      Computes (fun b => u (f b)) (fun b => v (f b))
  | trans {A : Type} {u v w : A → Word} (h : Computes u v) (g : Computes v w) : Computes u w
  | pair {A : Type} {u v w : A → Word} (h : Computes u v) (g : Computes u w) :
      Computes u (fun a => Stack.pair (v a) (w a))
  | fst {A : Type} {u v w : A → Word}
      (h : Computes u (fun a => Stack.pair (v a) (w a))) : Computes u v
  | snd {A : Type} {u v w : A → Word}
      (h : Computes u (fun a => Stack.pair (v a) (w a))) : Computes u w
  | append {A : Type} {u v w : A → Word} (h : Computes u v) (g : Computes u w) :
      Computes u (fun a => v a ++ w a)
  | reverse {A : Type} {u v : A → Word} (h : Computes u v) :
      Computes u (fun a => (v a).reverse)
  | head {A : Type} {u v : A → Word} (h : Computes u v) :
      Computes u (fun a => [(v a).headD false])
  | tail {A : Type} {u v : A → Word} (h : Computes u v) :
      Computes u (fun a => (v a).tail)
  | isEmpty {A : Type} {u v : A → Word} (h : Computes u v) :
      Computes u (fun a => [(v a).isEmpty])
  | branch {A : Type} {u v : A → Word} {b : A → Bool}
      (hb : Computes u (fun a => [b a]))
      (ht : Computes (fun a : {a // b a = true} => u a.val) (fun a => v a.val))
      (hf : Computes (fun a : {a // b a = false} => u a.val) (fun a => v a.val)) :
      Computes u v
  | foldr {A B : Type} {u v : A → Word} {z : A → B} {enc : B → Word}
      {step : A → Bool → B → B}
      (hv : Computes u v) (hz : Computes u (fun a => enc (z a)))
      (hf : Computes (fun t : A × Bool × B => Stack.pair (u t.1)
        (Stack.pair [t.2.1] (enc t.2.2))) (fun t => enc (step t.1 t.2.1 t.2.2)))
      (p : ℕ[X]) (hp : ∀ a s, s <:+ v a →
        (enc (s.foldr (step a) (z a))).length ≤ p.eval (u a).length) :
      Computes u (fun a => enc ((v a).foldr (step a) (z a)))

namespace Computes
variable {A B : Type} {u v w : A → Word} {b : A → Bool}

theorem congr (h : Computes u v) (he : ∀ a, v a = w a) : Computes u w :=
  funext he ▸ h

theorem cons (hb : Computes u (fun a => [b a])) (h : Computes u v) :
    Computes u (fun a => b a :: v a) := hb.append h

theorem cond (hb : Computes u (fun a => [b a])) (ht : Computes u v) (hf : Computes u w) :
    Computes u (fun a => if b a then v a else w a) := by
  apply hb.branch
  · exact (ht.reindex Subtype.val).congr (fun a => by rw [if_pos a.property])
  · exact (hf.reindex Subtype.val).congr (fun a => by simp [a.property])

end Computes
end PlanarHgas.Stack
