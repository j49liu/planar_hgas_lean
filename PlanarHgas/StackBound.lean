import PlanarHgas.StackMoves
import PlanarHgas.BitPrograms

/-! Polynomial bounds relative to a size parameter, which can include
the cost of the original computation as well as the input length. -/
namespace PlanarHgas.Stack
open BitWords Polynomial Cmd

variable {A B : Type} {n m k : A → ℕ} {u v w : A → Word}

def Small (n m : A → ℕ) := ∃ p : ℕ[X], ∀ a, m a ≤ p.eval (n a)

namespace Small

theorem id : Small n n := ⟨X,fun _ => by rw [eval_X]⟩
theorem const (c : ℕ) : Small n (fun _ => c) := ⟨C c,fun _ => by rw [eval_C]⟩
theorem le (h : ∀ a, m a ≤ n a) : Small n m :=
  ⟨X,fun a => by rw [eval_X]; exact h a⟩
theorem mono (h : Small n m) (he : ∀ a, k a ≤ m a) : Small n k := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun a => (he a).trans (hp a)⟩
theorem reindex (h : Small n m) (f : B → A) : Small (fun b => n (f b)) (fun b => m (f b)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun b => hp (f b)⟩
theorem add (h : Small n m) (g : Small n k) : Small n (fun a => m a + k a) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p+q,fun a => by rw [eval_add]; exact Nat.add_le_add (hp a) (hq a)⟩
theorem mul (h : Small n m) (g : Small n k) : Small n (fun a => m a * k a) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p*q,fun a => by rw [eval_mul]; exact Nat.mul_le_mul (hp a) (hq a)⟩
theorem trans (h : Small n m) (g : Small m k) : Small n k := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨q.comp p,fun a => by rw [eval_comp]; exact (hq a).trans (BitModel.poly_mono _ (hp a))⟩

theorem pair (h : Small n (fun a => (u a).length)) (g : Small n (fun a => (v a).length)) :
    Small n (fun a => (Stack.pair (u a) (v a)).length) := by
  simp only [length_pair]
  exact (((const 2).mul h).add (.const 1)).add g

end Small

structure Build (n : A → ℕ) (u v : A → Word) : Prop where
  input : Small n (fun a => (u a).length)
  program : ∃ (p : Cmd 1 1) (q : ℕ[X]), ∀ a, p.Runs [u a] [v a] (q.eval (n a))

namespace Build
theorem mk' (h : Small n (fun a => (u a).length)) (p : Cmd 1 1)
    (t : A → ℕ) (ht : Small n t) (hp : ∀ a, p.Runs [u a] [v a] (t a)) : Build n u v := by
  obtain ⟨q,hq⟩ := ht
  exact ⟨h,p,q,fun a => (hp a).mono (hq a)⟩

theorem output (h : Build n u v) : Small n (fun a => (v a).length) := by
  obtain ⟨p,q,hp⟩ := h.program
  apply (h.input.add (show Small n (fun a => q.eval (n a)) from ⟨q,fun _ => le_rfl⟩)).mono
  intro a
  simpa using (hp a).growth

theorem reindex (h : Build n u v) (f : B → A) :
    Build (fun b => n (f b)) (fun b => u (f b)) (fun b => v (f b)) := by
  obtain ⟨p,q,hp⟩ := h.program
  exact ⟨h.input.reindex f,p,q,fun b => hp (f b)⟩

theorem param (h : Build n u v) (h' : Small m n) : Build m u v := by
  obtain ⟨p,q,hp⟩ := h.program
  exact mk' (h'.trans h.input) p _ (h'.trans ⟨q,fun _ => le_rfl⟩) hp

theorem id (h : Small n (fun a => (u a).length)) : Build n u u :=
  mk' h skip _ (.const 0) (fun _ => .skip)

theorem const (h : Small n (fun a => (u a).length)) (x : Word) : Build n u (fun _ => x) := by
  apply mk' h (erase.seq (new.seq (emit x))) _
    ((h.add (.const 2)).add (.const (1+x.length)))
  intro a
  simpa using (erase_runs (i := 0) (s := []) (u a)).seq (Runs.new.seq (emit_runs x []))

theorem trans (h : Build n u v) (g : Build n v w) : Build n u w := by
  obtain ⟨p,q,hp⟩ := h.program
  obtain ⟨p',q',hp'⟩ := g.program
  exact ⟨h.input,p.seq p',q+q',fun a => by rw [eval_add]; exact (hp a).seq (hp' a)⟩

theorem congr (h : Build n u v) (e : ∀ a, v a = w a) : Build n u w := funext e ▸ h

theorem outputOp (h : Build n u v) (p : Cmd 1 1) {c : ℕ}
    (ht : ∀ a, p.Runs [v a] [w a] (c * (v a).length + c)) : Build n u w :=
  h.trans (mk' h.output p _ (((Small.const c).mul h.output).add (.const c)) ht)

theorem parallel (h : Build n u v) (g : Build n u w)
    (p : Cmd 2 1) {y : A → Word} {c : ℕ}
    (ht : ∀ a, p.Runs [v a,w a] [y a] (c * (v a).length + c)) : Build n u y := by
  obtain ⟨f,q,hf⟩ := h.program
  obtain ⟨r,d,hr⟩ := g.program
  have hq : Small n (fun a => q.eval (n a)) := ⟨q, fun _ => le_rfl⟩
  have hd : Small n (fun a => d.eval (n a)) := ⟨d, fun _ => le_rfl⟩
  apply mk' h.input (dup.seq (f.under.seq (swap.seq (r.under.seq p)))) _
    ((((Small.const 7).mul h.input).add (.const 14)).add (hq.add ((Small.const 1).add
      (hd.add (((Small.const c).mul h.output).add (.const c))))))
  intro a
  exact (dup_runs _).seq (((hf a).under _).seq (Runs.swap.seq (((hr a).under _).seq (ht a))))

theorem pair (h : Build n u v) (g : Build n u w) :
    Build n u (fun a => Stack.pair (v a) (w a)) :=
  h.parallel g join (c := 7) (fun _ => (join_runs _ _).mono (by omega))

theorem append (h : Build n u v) (g : Build n u w) :
    Build n u (fun a => v a ++ w a) :=
  h.parallel g Cmd.append (c := 6) (fun _ => (append_runs _ _).mono (by omega))

theorem fst (h : Build n u (fun a => Stack.pair (v a) (w a))) : Build n u v :=
  h.outputOp (separate.seq erase.under) (c := 10) (fun _ =>
    ((separate_runs _ _).seq ((erase_runs _).under _)).mono (by rw [length_pair]; omega))

theorem snd (h : Build n u (fun a => Stack.pair (v a) (w a))) : Build n u w :=
  h.outputOp (separate.seq erase) (c := 10) (fun _ =>
    ((separate_runs _ _).seq (erase_runs _)).mono (by rw [length_pair]; omega))

theorem reverse (h : Build n u v) : Build n u (fun a => (v a).reverse) :=
  h.outputOp rev (c := 4) (fun _ => (rev_runs _).mono (by omega))

theorem tail (h : Build n u v) : Build n u (fun a => (v a).tail) := by
  apply h.outputOp (pop skip (fun _ => skip)) (c := 1)
  intro a
  cases v a with
  | nil => exact .empty .skip
  | cons b t => exact (Runs.bit .skip).mono (by omega)

theorem inspect (h : Build n u v) (x : Bool) (f : Bool → Bool) :
    Build n u (fun a => [match v a with | [] => x | b::_ => f b]) := by
  apply h.outputOp (pop (push x)
    (fun b => erase.seq (new.seq (push (f b))))) (c := 5)
  intro a
  cases v a with
  | nil => exact (Runs.empty .push).mono (by simp)
  | cons b t => exact (Runs.bit ((erase_runs _).seq (Runs.new.seq .push))).mono (by simp; omega)

theorem head (h : Build n u v) : Build n u (fun a => [(v a).headD false]) :=
  (h.inspect false _root_.id).congr (fun a => by cases v a <;> rfl)

theorem isEmpty (h : Build n u v) : Build n u (fun a => [(v a).isEmpty]) :=
  (h.inspect true (fun _ => false)).congr (fun a => by cases v a <;> rfl)

theorem branch {b : A → Bool} (hb : Build n u (fun a => [b a]))
    (ht : Build (fun a : {a // b a = true} => n a.val) (fun a => u a.val) (fun a => v a.val))
    (hf : Build (fun a : {a // b a = false} => n a.val) (fun a => u a.val) (fun a => v a.val)) :
    Build n u v := by
  have h := hb.append (.id hb.input)
  obtain ⟨p,q,hp⟩ := ht.program
  obtain ⟨r,d,hr⟩ := hf.program
  apply h.trans
  refine ⟨h.output,pop skip (fun e => if e then p else r),q+d+1,?_⟩
  intro a
  rw [eval_add,eval_one,eval_add]
  change Runs _ [b a :: u a] _ _
  cases e : b a with
  | true =>
    apply Runs.bit
    exact (hp ⟨a,e⟩).mono (Nat.le_add_right ..)
  | false =>
    apply Runs.bit
    exact (hr ⟨a,e⟩).mono (Nat.le_add_left ..)

end Build
end PlanarHgas.Stack
