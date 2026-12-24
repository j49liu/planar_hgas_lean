import PlanarHgas.StackStream

/-! Fold from the right, with a uniform polynomial allowance for each
reachable body input. No state that the computation skips is charged. -/
namespace PlanarHgas.Stack
open BitWords Cmd Polynomial

variable {A B D : Type} {e : B → Word} {c : D → Word}

namespace Cmd

def call (p : Cmd 1 1) : Cmd 3 2 :=
  swap.seq (dup.seq (join.under.under.seq (join.under.seq p.under)))

theorem call_runs {p : Cmd 1 1} {x a z w : Word} {k : ℕ}
    (h : p.Runs [pair x (pair a z)] [w] k) :
    (call p).Runs [a,x,z] [x,w] (12*x.length+5*a.length+29+k) := by
  exact (Runs.swap.seq ((dup_runs _).seq (((join_runs _ _).under _ |>.under _).seq
    (((join_runs _ _).under _).seq (h.under _))))).mono (by omega)

def foldBody (p : Cmd 1 1) (b : Bool) : Cmd 3 3 :=
  (push b).seq (separate.seq (swap.seq (call p).under))

def foldProgram (p : Cmd 1 1) : Cmd 1 1 :=
  separate.seq (separate.under.seq (revStream.seq
    ((loop (fun _ => true) (foldBody p)).seq (free.seq erase))))

variable {x : Word} {p : Cmd 1 1} {k : ℕ} {f : B → D → D} {z : D} {xs : List B}

private theorem process (h : ∀ b s, b::s <:+ xs →
    p.Runs [pair x (pair (e b) (c (s.foldr f z)))] [c (f b (s.foldr f z))] k)
    (ys s : List B) (he : ys.reverse ++ s = xs) :
    Runs (loop (fun _ => true) (foldBody p))
      [stream e ys,x,c (s.foldr f z)] [[],x,c (xs.foldr f z)]
      (10*(stream e ys).length+(12*x.length+k+40)*ys.length+1) := by
  induction ys generalizing s with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at he
    subst s
    simp only [stream_nil,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact .done
  | cons a ys ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at he
    have hf := call_runs (h a s ⟨_,he⟩)
    have ht := ih (a::s) he
    rw [stream_cons,length_pair,List.length_cons,Nat.mul_add (12*x.length+k+40),Nat.mul_one]
    obtain ⟨b,r,he'⟩ := nonempty_pair (e a) (stream e ys)
    have hd := separate_runs (i := 2) (s := [x,c (s.foldr f z)]) (e a) (stream e ys)
    rw [he'] at hd ⊢
    exact (Runs.again (b := b) rfl (Runs.push.seq
      (hd.seq (Runs.swap.seq (hf.under _)))) ht).mono (by omega)

theorem foldProgram_runs (h : ∀ b s, b::s <:+ xs →
    p.Runs [pair x (pair (e b) (c (s.foldr f z)))] [c (f b (s.foldr f z))] k) :
    (foldProgram p).Runs [pair (stream e xs) (pair x (c z))] [c (xs.foldr f z)]
      (33*(stream e xs).length+6*x.length+(12*x.length+k+40)*xs.length+24) := by
  have ht := process h xs.reverse [] (by simp)
  rw [stream_reverse,List.length_reverse] at ht
  exact ((separate_runs _ _).seq (((separate_runs _ _).under _).seq
    ((revStream_runs e xs).seq (ht.seq (Runs.free.seq (erase_runs _)))))).mono (by omega)

end Cmd

abbrev Tail (l : A → List B) := {t : A × B × List B // t.2.1::t.2.2 <:+ l t.1}

def acc (l : A → List B) (f : A → B → D → D) (z : A → D) (t : Tail l) :=
  t.val.2.2.foldr (f t.val.1) (z t.val.1)

theorem Build.foldr {n : A → ℕ} {u : A → Word} {l : A → List B} {z : A → D}
    {f : A → B → D → D}
    (hl : Build n u (fun a => stream e (l a)))
    (hz : Build n u (fun a => c (z a)))
    (hf : Build (fun t : Tail l => n t.val.1)
      (fun t => Stack.pair (u t.val.1) (Stack.pair (e t.val.2.1) (c (acc l f z t))))
      (fun t => c (f t.val.1 t.val.2.1 (acc l f z t)))) :
    Build n u (fun a => c ((l a).foldr (f a) (z a))) := by
  obtain ⟨p,q,hp⟩ := hf.program
  have h := hl.pair ((Build.id hl.input).pair hz)
  have hq : Small n (fun a => q.eval (n a)) := ⟨q,fun _ => le_rfl⟩
  have ht := ((((Small.const 33).mul hl.output).add ((Small.const 6).mul hl.input)).add
    (((((Small.const 12).mul hl.input).add hq).add (.const 40)).mul
      (hl.output.mono (k := fun a => (l a).length) (fun _ => stream_length _ _)))).add (.const 24)
  apply h.trans
  apply Build.mk' h.output (foldProgram p) _ ht
  intro a
  apply foldProgram_runs
  exact fun b s hs => hp ⟨(a,b,s),hs⟩

end PlanarHgas.Stack
