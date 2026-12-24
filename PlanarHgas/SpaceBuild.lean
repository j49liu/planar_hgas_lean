import PlanarHgas.SpacePath

/-! Polynomial-space programs on encoded parameters. The iteration
rule charges the maximum space over all calls of the body. Its counter
need not be polynomially bounded as a number. -/
namespace PlanarHgas.Stack
open BitWords Polynomial Cmd

variable {A B : Type} {n m : A → ℕ} {u v w : A → Word}

structure SpaceBuild (n : A → ℕ) (u v : A → Word) : Prop where
  input : Small n (fun a => (u a).length)
  output : Small n (fun a => (v a).length)
  program : ∃ (p : Cmd 1 1) (q : ℕ[X]), ∀ a, p.Peak [u a] [v a] (q.eval (n a))

theorem Build.space (h : Build n u v) : SpaceBuild n u v := by
  obtain ⟨p,q,hp⟩ := h.program
  obtain ⟨r,hr⟩ := h.input
  exact ⟨h.input,h.output,p,r+q,fun a =>
    ((hp a).peak rfl).mono (by simp [eval_add,hr a])⟩

namespace SpaceBuild

theorem reindex (h : SpaceBuild n u v) (f : B → A) :
    SpaceBuild (fun b => n (f b)) (fun b => u (f b)) (fun b => v (f b)) := by
  obtain ⟨p,q,hp⟩ := h.program
  exact ⟨h.input.reindex f,h.output.reindex f,p,q,fun b => hp (f b)⟩

theorem param (h : SpaceBuild n u v) (hn : Small m n) : SpaceBuild m u v := by
  obtain ⟨p,q,hp⟩ := h.program
  obtain ⟨r,hr⟩ := id hn
  exact ⟨hn.trans h.input,hn.trans h.output,p,q.comp r,fun a =>
    (hp a).mono (by rw [eval_comp]; exact BitModel.poly_mono q (hr a))⟩

theorem trans (h : SpaceBuild n u v) (k : SpaceBuild n v w) : SpaceBuild n u w := by
  obtain ⟨p,q,hp⟩ := h.program
  obtain ⟨r,s,hr⟩ := k.program
  refine ⟨h.input,k.output,p.seq r,q+s,fun a => ?_⟩
  rw [eval_add]
  exact ((hp a).mono (Nat.le_add_right _ _)).seq ((hr a).mono (Nat.le_add_left _ _))

theorem congr (h : SpaceBuild n u v) (e : ∀ a, v a = w a) : SpaceBuild n u w :=
  funext e ▸ h

theorem parallel (h : SpaceBuild n u v) (g : SpaceBuild n u w)
    (p : Cmd 2 1) {y : A → Word} (hy : Small n (fun a => (y a).length)) {c : ℕ}
    (ht : ∀ a, p.Runs [v a,w a] [y a] (c*(v a).length+c)) : SpaceBuild n u y := by
  obtain ⟨f,q,hf⟩ := h.program
  obtain ⟨r,d,hr⟩ := g.program
  obtain ⟨s,hs⟩ := h.input
  obtain ⟨t,ht'⟩ := h.output
  obtain ⟨e,he⟩ := g.output
  refine ⟨h.input,hy,dup.seq (f.under.seq (swap.seq (r.under.seq p))),
    C 10*s+(C c+C 3)*t+e+q+d+C (c+20),fun a => ?_⟩
  simp only [eval_add,eval_mul,eval_C]
  have h' := hs a
  have h'' := ht' a
  have h''' := he a
  dsimp only at h' h'' h'''
  have := Nat.mul_le_mul_left c h''
  rw [Nat.add_mul]
  apply Peak.seq (((dup_runs (i := 0) (s := []) (u a)).peak rfl).mono (by simp; omega))
  apply Peak.seq (((hf a).under _).mono (by omega))
  apply Peak.seq (((Runs.swap (i := 0) (x := []) (a := u a) (b := v a)).peak rfl).mono (by simp; omega))
  apply Peak.seq (((hr a).under _).mono (by omega))
  exact ((ht a).peak rfl).mono (by simp; omega)

theorem pair (h : SpaceBuild n u v) (g : SpaceBuild n u w) :
    SpaceBuild n u (fun a => Stack.pair (v a) (w a)) :=
  h.parallel g join (h.output.pair g.output) (c := 7) (fun _ => (join_runs _ _).mono (by omega))

theorem append (h : SpaceBuild n u v) (g : SpaceBuild n u w) :
    SpaceBuild n u (fun a => v a ++ w a) :=
  h.parallel g Cmd.append (by simpa using h.output.add g.output)
    (c := 6) (fun _ => (append_runs _ _).mono (by omega))

abbrev Index (m : A → ℕ) := {t : A × ℕ // t.2 ≤ m t.1}

def flagged (m : A → ℕ) (s : A → ℕ → Word) (a : A) (i : ℕ) : Word :=
  decide (i < m a) :: s a i

private theorem loop_peak {s : A → ℕ → Word} {a : A} {p : Cmd 1 1} {b : ℕ}
    (hl : ∀ i ≤ m a, (s a i).length+2 ≤ b)
    (ht : ∀ i < m a, p.Peak [s a i] [flagged m s a (i+1)] b)
    (i : ℕ) (hi : i ≤ m a) :
    Peak (loop id (fun _ => p)) [flagged m s a i] [s a (m a)] b := by
  induction hi using Nat.decreasingInduction with
  | self =>
    simp only [flagged,lt_self_iff_false,decide_false]
    exact Peak.stop (hl _ le_rfl)
  | of_succ i hi ih =>
    rw [flagged,decide_eq_true hi]
    exact Peak.again (hl i hi.le) (ht i hi) ih

/-- Each iteration pops a continue bit, leaving just the encoded
state. The body computes the next bit and state on the same stacks. -/
theorem loop {s : A → ℕ → Word}
    (h : SpaceBuild n u (fun a => flagged m s a 0))
    (k : SpaceBuild (fun t : Index m => n t.val.1)
      (fun t => s t.val.1 t.val.2)
      (fun t => flagged m s t.val.1 (t.val.2+1))) :
    SpaceBuild n u (fun a => s a (m a)) := by
  obtain ⟨p,q,hp⟩ := k.program
  obtain ⟨r,hr⟩ := k.input
  refine h.trans ⟨h.output,⟨r,fun a => hr ⟨(a,m a),le_rfl⟩⟩,
    Cmd.loop id (fun _ => p),q+r+C 2,fun a => ?_⟩
  rw [eval_add,eval_add,eval_C]
  refine loop_peak ?_ ?_ 0 (Nat.zero_le _)
  · intro i hi
    have ht : (s a i).length ≤ r.eval (n a) := hr ⟨(a,i),hi⟩
    omega
  · intro i hi
    exact (hp ⟨(a,i),hi.le⟩).mono (by dsimp only; omega)

end SpaceBuild

namespace Graph

def PSPACE (P : Word → Prop) :=
  ∃ (f : Word → Bool) (L : Type) (_ : Finite L) (p : L → Instr L)
    (start : L) (r : ℕ) (q : ℕ[X]), ∀ w : Word,
      (f w = true ↔ P w) ∧
      (∃ t l, (step p)^[t] (start,[w]) = (l,[[f w]]) ∧ p l = .halt) ∧
      ∀ k, ((step p)^[k] (start,[w])).2.length ≤ r ∧
        weight ((step p)^[k] (start,[w])).2 ≤ q.eval w.length

theorem pspace_of_space {P : Word → Prop} {f : Word → Bool}
    (h : SpaceBuild List.length (fun w => w) (fun w => [f w]))
    (he : ∀ w, f w = true ↔ P w) : PSPACE P := by
  obtain ⟨p,q,hp⟩ := h.program
  refine ⟨f,Option (p.compile 0).Label,inferInstance,(p.compile 0).code,
    (p.compile 0).entry,p.registers,q,fun w => ?_⟩
  obtain ⟨⟨t,ht⟩,hb⟩ := (hp w).control.final rfl
  exact ⟨he w,⟨t,none,ht,rfl⟩,hb⟩

end Graph
end PlanarHgas.Stack
