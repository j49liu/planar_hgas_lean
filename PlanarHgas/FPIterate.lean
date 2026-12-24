import PlanarHgas.FPFuel

/-! Iteration with a polynomial bound on the number of steps and a
separate bound on the width at each step, including the initial state. -/
namespace PlanarHgas.BitModel
open Polynomial List

variable {A B : Type} [Width A] [Width B] [HasFuel A] {n : A → ℕ}

theorem FP.iterate {z : A → B} {f : A × B → B}
    (hn : FP n) (hz : FP z) (hf : FP f) (p q : ℕ[X])
    (hp : ∀ x, n x ≤ p.eval (bits x))
    (hq : ∀ x k, k ≤ n x → bits ((fun y => f (x,y))^[k] (z x)) ≤ q.eval (bits x)) :
    FP (fun x => (fun y => f (x,y))^[n x] (z x)) := by
  let step := fun t : A × Unit × B => f (t.1,t.2.2)
  have hs : FP step := hf.comp (FP.id.fst.pair FP.id.snd.snd)
  have he (x : A) (xs : List Unit) :
      fold step x (z x) xs = (fun y => f (x,y))^[xs.length] (z x) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change f (x,fold step x (z x) xs) = _
      rw [ih,length_cons,Function.iterate_succ_apply']
  refine ((hn.unary p hp).reduce hz hs q ?_).congr (fun x => by rw [he,length_replicate])
  intro x l hl
  rw [he]
  exact hq _ _ (by simpa using hl.length_le)


theorem bits_range (m : ℕ) : bits (List.range m) ≤ m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,bits_append,bits_cons,bits_nil,bits_nat]
    have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
    nlinarith

theorem FP.range (hn : FP n) (p : ℕ[X]) (hp : ∀ a, n a ≤ p.eval (bits a)) :
    FP (fun a => List.range (n a)) := by
  let step := fun t : A × List ℕ => t.2 ++ [t.2.length]
  have hs : FP step := FP.id.snd.append (FP.id.snd.length.cons (.const []))
  have he (x : A) (m : ℕ) :
      (fun ys => step (x,ys))^[m] [] = List.range m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih,List.range_succ]; simp [step]
  refine (hn.iterate (.const []) hs p (p*(p+1)) hp ?_).congr (fun a => he a _)
  intro x k hk
  rw [he,eval_mul,eval_add,eval_one]
  exact (bits_range k).trans (Nat.mul_le_mul (hk.trans (hp x))
    (Nat.add_le_add_right (hk.trans (hp x)) _))

end PlanarHgas.BitModel
