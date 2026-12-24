import PlanarHgas.Stack
import Mathlib.Tactic.Ring

/-! Unsigned numerals on binary stacks. Numerals are stored least
significant bit first. Repeatedly shifting a bit onto the high part
also removes all redundant high zeros. -/
namespace PlanarHgas.Stack
open BitWords Polynomial

theorem magnitude_bits (n : ℕ) : magnitude n.bits = n :=
  (magnitude_append_zero n.bits).symm.trans (magnitude_natWord n)

theorem bit_value (b : Bool) (n : ℕ) : Nat.bit b n = 2*n+b.toNat := by
  cases b <;> simp [Nat.bit]

theorem magnitude_cons (b : Bool) (w : Word) :
    magnitude (b::w) = 2*magnitude w + b.toNat := bit_value _ _

theorem magnitude_push (w : Word) (b : Bool) :
    magnitude (w ++ [b]) = magnitude w + 2^w.length * b.toNat := by
  induction w with
  | nil => simp [magnitude_cons,show magnitude [] = 0 from rfl]
  | cons a w ih =>
    rw [List.cons_append,magnitude_cons,magnitude_cons,ih,List.length_cons,pow_succ]
    ring

theorem bits_empty (n : ℕ) : n.bits.isEmpty = decide (n = 0) := by
  by_cases hn : n = 0
  · subst n; rfl
  have h : n.bits ≠ [] := fun he => hn ((magnitude_bits n).symm.trans
    ((congrArg magnitude he).trans rfl))
  simp [hn,h]

namespace Computes
variable {A : Type} {u : A → Word} {b c d : A → Bool} {n : A → ℕ}

theorem unaryBool (hb : Computes u (fun x => [b x])) (f : Bool → Bool) :
    Computes u (fun x => [f (b x)]) := by
  apply (hb.cond (.const [f true]) (.const [f false])).congr
  intro x
  cases b x <;> rfl

theorem binaryBool (hb : Computes u (fun x => [b x])) (hc : Computes u (fun x => [c x]))
    (f : Bool → Bool → Bool) : Computes u (fun x => [f (b x) (c x)]) := by
  apply (hb.cond (hc.unaryBool (f true)) (hc.unaryBool (f false))).congr
  intro x
  cases b x <;> rfl

theorem ternaryBool (hb : Computes u (fun x => [b x])) (hc : Computes u (fun x => [c x]))
    (hd : Computes u (fun x => [d x])) (f : Bool → Bool → Bool → Bool) :
    Computes u (fun x => [f (b x) (c x) (d x)]) := by
  apply (hb.cond (hc.binaryBool hd (f true)) (hc.binaryBool hd (f false))).congr
  intro x
  cases b x <;> rfl

theorem isZero (hn : Computes u (fun x => (n x).bits)) :
    Computes u (fun x => [decide (n x = 0)]) :=
  hn.isEmpty.congr (fun x => by rw [bits_empty])

theorem bit (hb : Computes u (fun x => [b x])) (hn : Computes u (fun x => (n x).bits)) :
    Computes u (fun x => (Nat.bit (b x) (n x)).bits) := by
  apply (hb.cond (hb.cons hn) (hn.isZero.cond (.const []) (hb.cons hn))).congr
  intro x
  cases b x with
  | true => exact (Nat.bits_append_bit _ _ (fun _ => rfl)).symm
  | false =>
    by_cases h : n x = 0
    · rw [h]; rfl
    · simp [h]

end Computes

theorem number : Computes (fun w : Word => w) (fun w => (magnitude w).bits) := by
  refine Computes.foldr (z := fun _ => 0) (enc := Nat.bits)
    (step := fun _ => Nat.bit) .id (.const []) ?_ X ?_
  · exact Computes.id.snd.fst.bit Computes.id.snd.snd
  · intro w s hs
    rw [eval_X,Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (magnitude_bound s)).trans hs.length_le

theorem digits : Computes Nat.bits natWord :=
  Computes.id.append (.const [false])

end PlanarHgas.Stack

