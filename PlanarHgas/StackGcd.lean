import PlanarHgas.StackNat
import PlanarHgas.StackBits
import PlanarHgas.FPAlgLcm

/-! Rational normalization uses the binary Euclidean algorithm with
a fixed number of ticks per bit of the first argument. -/
namespace PlanarHgas.Stack
open BitWords Polynomial DenseRat.Binary
open private euclid euclid_eq euclid_bound from PlanarHgas.FPAlgLcm

abbrev NN := ℕ × ℕ
def twoN (x : NN) := pair x.1.bits x.2.bits

theorem gcd_of_mod
    (mod : Computes twoN (fun t => (t.1 % t.2).bits)) :
    Computes twoN (fun t => (Nat.gcd t.1 t.2).bits) := by
  have left : Computes twoN (fun x => x.1.bits) :=
    (Computes.id (u := fun x : NN => pair x.1.bits x.2.bits)).fst
  have right : Computes twoN (fun x => x.2.bits) :=
    (Computes.id (u := fun x : NN => pair x.1.bits x.2.bits)).snd
  have r := (right.pair left).trans (mod.reindex (fun x : NN => (x.2,x.1)))
  have hs : Computes twoN (fun x => twoN (euclid x)) := by
    apply (left.isZero.cond Computes.id (r.pair left)).congr
    intro x
    simp [euclid,twoN]
    split <;> rfl
  have hstep : Computes
      (fun t : NN × Bool × NN => pair (twoN t.1) (pair [t.2.1] (twoN t.2.2)))
      (fun t => twoN (euclid t.2.2)) :=
    Computes.id.snd.snd.trans (hs.reindex (fun t : NN × Bool × NN => t.2.2))
  have he (x : NN) (l : Word) :
      l.foldr (fun _ y => euclid y) x = euclid^[l.length] x := by
    induction l with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons,ih,List.length_cons,Function.iterate_succ_apply']
  have hb (x : NN) (l : Word) : (twoN (euclid^[l.length] x)).length ≤ 3*(twoN x).length := by
    obtain ⟨a,b⟩ := x
    let x := (a,b)
    have h := euclid_bound x.1 x.2 l.length
    have hu (i : ℕ) (hi : i ≤ max x.1 x.2) : i.size ≤ x.1.size+x.2.size := by
      rcases le_max_iff.mp hi with h|h
      · exact (Nat.size_le_size h).trans (Nat.le_add_right ..)
      · exact (Nat.size_le_size h).trans (Nat.le_add_left ..)
    have h₁ := hu _ h.1
    have h₂ := hu _ h.2
    dsimp only [x] at h₁ h₂
    simp only [twoN,length_pair,Nat.size_eq_bits_len]
    omega
  have hrun := Computes.foldr (enc := twoN) (z := fun t => t)
    (step := fun _ _ y => euclid y) (left.append left) Computes.id hstep (C 3 * X)
    (by intro x l _; rw [he,eval_mul,eval_C,eval_X]; exact hb _ _)
  unfold twoN at hrun
  apply hrun.snd.congr
  rintro ⟨x,y⟩
  rw [he,List.length_append,Nat.size_eq_bits_len,← two_mul]
  rw [euclid_eq,boundedGcd_eq _ _ le_rfl]

theorem gcd : Computes twoN (fun t => (Nat.gcd t.1 t.2).bits) := gcd_of_mod nmod

theorem Computes.gcd {A : Type} {u : A → Word} {f g : A → ℕ}
    (hf : Computes u (fun a => (f a).bits)) (hg : Computes u (fun a => (g a).bits)) :
    Computes u (fun a => (Nat.gcd (f a) (g a)).bits) :=
  (hf.pair hg).trans (Stack.gcd.reindex (fun a => (f a,g a)))

end PlanarHgas.Stack
