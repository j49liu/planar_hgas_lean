import PlanarHgas.OracleExec
import PlanarHgas.SpaceBuild

/-! Polynomial-time bounds for linked oracle routines. The parameter
can be the size of the original input even when the current routine
acts on an intermediate encoding. -/

namespace PlanarHgas.Stack.Ask
open BitWords Polynomial Cmd SpaceBuild

variable {A B : Type} {o : Word → Bool} {n m : A → ℕ} {u v w : A → Word}

structure Compiled (o : Word → Bool) (n : A → ℕ) (u v : A → Word) : Prop where
  input : Small n (fun a => (u a).length)
  output : Small n (fun a => (v a).length)
  program : ∃ (p : Routine) (q : ℕ[X]), ∀ a, p.Runs o [u a] [v a] (q.eval (n a))

namespace Compiled

theorem plain (h : Build n u v) : Compiled o n u v := by
  obtain ⟨f,q,hf⟩ := h.program
  exact ⟨h.input,h.output,.plain f,q,fun a => .plain (hf a) rfl⟩

theorem reindex (h : Compiled o n u v) (f : B → A) :
    Compiled o (fun b => n (f b)) (fun b => u (f b)) (fun b => v (f b)) := by
  obtain ⟨p,q,hp⟩ := h.program
  exact ⟨h.input.reindex f,h.output.reindex f,p,q,fun b => hp (f b)⟩

theorem param (h : Compiled o n u v) (hn : Small m n) : Compiled o m u v := by
  obtain ⟨p,q,hp⟩ := h.program
  obtain ⟨r,hr⟩ := id hn
  exact ⟨hn.trans h.input,hn.trans h.output,p,q.comp r,fun a =>
    (hp a).mono (by rw [eval_comp]; exact BitModel.poly_mono q (hr a))⟩

theorem trans (h : Compiled o n u v) (k : Compiled o n v w) : Compiled o n u w := by
  obtain ⟨p,q,hp⟩ := h.program
  obtain ⟨r,s,hr⟩ := k.program
  refine ⟨h.input,k.output,p.seq r,q+s,fun a => ?_⟩
  rw [eval_add]
  exact (hp a).seq (hr a)

theorem congr (h : Compiled o n u v) (e : ∀ a, v a = w a) : Compiled o n u w :=
  funext e ▸ h

/-- The oracle operation pushes a bit. The following ordinary program
clears the query, charging for the entire word. -/
theorem query (h : Small n (fun a => (u a).length)) :
    Compiled o n u (fun a => [o (u a)]) := by
  have hb : Compiled o n u (fun a => o (u a) :: u a) :=
    ⟨h,h.add (.const 1),.query,1,fun a => by rw [eval_one]; exact .query _⟩
  exact hb.trans (plain (Build.id hb.output).head)

private theorem parallel (h : Compiled o n u v) (g : Compiled o n u w)
    (p : Cmd 2 1) {y : A → Word} (hy : Small n (fun a => (y a).length)) {c : ℕ}
    (ht : ∀ a, p.Runs [v a,w a] [y a] (c*(v a).length+c)) : Compiled o n u y := by
  obtain ⟨f,q,hf⟩ := h.program
  obtain ⟨r,d,hr⟩ := g.program
  have hq : Small n (fun a => q.eval (n a)) := ⟨q,fun _ => le_rfl⟩
  have hd : Small n (fun a => d.eval (n a)) := ⟨d,fun _ => le_rfl⟩
  obtain ⟨b,hb⟩ := (((Small.const 7).mul h.input).add (.const 14)).add
    (hq.add ((Small.const 1).add (hd.add (((Small.const c).mul h.output).add (.const c)))))
  let body := (Routine.plain (dup (i := 0))).seq (f.under.seq
    ((Routine.plain (swap (i := 0))).seq (r.under.seq (.plain p))))
  refine ⟨h.input,hy,body,b,fun a => ?_⟩
  apply Routine.Runs.mono _ (hb a)
  exact (Routine.Runs.plain (dup_runs (s := []) (u a)) rfl).seq (((hf a).under _).seq
    ((Routine.Runs.plain Runs.swap rfl).seq (((hr a).under _).seq (.plain (ht a) rfl))))

theorem pair (h : Compiled o n u v) (g : Compiled o n u w) :
    Compiled o n u (fun a => Stack.pair (v a) (w a)) :=
  h.parallel g join (h.output.pair g.output) (c := 7) (fun _ => (join_runs _ _).mono (by omega))

theorem append (h : Compiled o n u v) (g : Compiled o n u w) :
    Compiled o n u (fun a => v a ++ w a) :=
  h.parallel g Cmd.append (by simpa using h.output.add g.output)
    (c := 6) (fun _ => (append_runs _ _).mono (by omega))

private theorem loop_runs {s : A → ℕ → Word} {a : A} {p : Routine} {b : ℕ}
    (ht : ∀ i < m a, p.Runs o [s a i] [flagged m s a (i+1)] b)
    (i : ℕ) (hi : i ≤ m a) :
    p.loop.Runs o [flagged m s a i] [s a (m a)] ((m a - i)*(b+1)+1) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [flagged,lt_self_iff_false,decide_false,Nat.sub_self,zero_mul,zero_add]
    exact .stop _
  | of_succ i hi ih =>
    rw [flagged,decide_eq_true hi]
    apply ((ht i hi).again ih).mono
    rw [show m a - i = m a - (i+1) + 1 by omega,Nat.succ_mul]
    omega

theorem loop {s : A → ℕ → Word} (hm : Small n m)
    (h : Compiled o n u (fun a => flagged m s a 0))
    (k : Compiled o (fun t : Index m => n t.val.1)
      (fun t => s t.val.1 t.val.2)
      (fun t => flagged m s t.val.1 (t.val.2+1))) :
    Compiled o n u (fun a => s a (m a)) := by
  obtain ⟨p,q,hp⟩ := k.program
  obtain ⟨r,hr⟩ := k.input
  obtain ⟨l,hl⟩ := hm
  refine h.trans ⟨h.output,⟨r,fun a => hr ⟨(a,m a),le_rfl⟩⟩,p.loop,l*(q+1)+1,fun a => ?_⟩
  apply (loop_runs (a := a) (s := s) (m := m) (p := p) (b := q.eval (n a))
    (fun i hi => hp ⟨(a,i),hi.le⟩) 0 (Nat.zero_le _)).mono
  rw [eval_add,eval_mul,eval_add,eval_one,Nat.sub_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl a)) _

theorem polytime {f : Word → Word} (h : Compiled o List.length id f) : Polytime o f := by
  obtain ⟨p,q,hp⟩ := h.program
  exact ⟨p.machine q,fun x => (hp x).machine⟩

end Compiled
end PlanarHgas.Stack.Ask
