import PlanarHgas.OracleBuild
import PlanarHgas.DOracle

/-! Compile relativized polynomial-time programs into binary oracle
machines. Intermediate data use their supplied finite word encodings.
The time polynomial for a subroutine is evaluated at its input width. -/

namespace PlanarHgas.BitModel
open BitWords Stack Ask Polynomial

variable {A B C : Type} [Width A] [Width B] [Width C]
  {o : Word → Bool} {f : A → B} {g : B → C}

theorem Relative.output (h : Relative o f) : Stack.Small bits (fun x => bits (f x)) := by
  induction h with
  | fp h => exact h.output
  | query => exact .const 1
  | @comp A B C _ _ _ g f _ _ ih ik => exact ik.trans (ih.reindex f)
  | pair _ _ ih ik => exact ih.add ik
  | iterate _ _ _ q hq _ _ => exact ⟨q,fun x => hq x _ le_rfl⟩

def Typed (o : Word → Bool) (f : A → B) :=
  Compiled o bits Width.code (fun x => Width.code (f x))

namespace Typed

theorem plain (h : FP f) : Typed o f := Compiled.plain h.build

theorem pair {v : A → C} (h : Typed o f) (k : Typed o v) :
    Typed o (fun x => (f x,v x)) := Compiled.pair h k

theorem pre (h : Typed o g) (k : FP f) : Typed o (fun x => g (f x)) :=
  Compiled.trans (plain k) ((Compiled.reindex h f).param k.output)

theorem post (h : Typed o f) (k : FP g) (hb : Stack.Small bits (fun x => bits (f x))) :
    Typed o (fun x => g (f x)) :=
  Compiled.trans h ((Compiled.reindex (plain k) f).param hb)

theorem query (o : Word → Bool) : Typed o o := by
  have h : Build bits Width.code (fun w : Word => w) :=
    (FP.id.build.congr (fun w => code_binary _)).unbinary
  exact (Compiled.plain h).trans (.query h.output)

/-- Carry the input and binary iteration count alongside the state.
One bit above this triple tells the graph whether to run the body. -/
theorem iterate {n : A → ℕ} {z : A → B} {u : A × B → B}
    (hn : Small n) (hz : Typed o z) (hu : Typed o u) (q : ℕ[X])
    (hq : ∀ x k, k ≤ n x → bits ((fun y => u (x,y))^[k] (z x)) ≤ q.eval (bits x)) :
    Typed o (fun x => (fun y => u (x,y))^[n x] (z x)) := by
  let s (x : A) (i : ℕ) := (x,i,(fun y => u (x,y))^[i] (z x))
  let w (x : A) (i : ℕ) := Width.code (s x i)
  have h₀ : Typed o (fun x => s x 0) :=
    (plain FP.id).pair ((plain (FP.const 0)).pair hz)
  have hstart : Compiled o bits Width.code (fun x => SpaceBuild.flagged n w x 0) :=
    Compiled.append (plain ((FP.const 0).nlt hn.fp)) h₀
  let step (t : A × ℕ × B) := (t.1,t.2.1 + 1,u (t.1,t.2.2))
  have hstep : Typed o step := (plain FP.id.fst).pair
    ((plain (FP.id.snd.fst.nadd (.const 1))).pair (hu.pre (FP.id.fst.pair FP.id.snd.snd)))
  have hbody : Compiled o bits Width.code (fun t : A × ℕ × B =>
      decide (t.2.1 + 1 < n t.1) :: Width.code (step t)) :=
    Compiled.append (plain ((FP.id.snd.fst.nadd (.const 1)).nlt (hn.fp.comp FP.id.fst))) hstep
  let idx (t : SpaceBuild.Index n) := s t.val.1 t.val.2
  have hsize : Stack.Small (fun t : SpaceBuild.Index n => bits t.val.1)
      (fun t => bits (idx t)) := by
    obtain ⟨p,hp⟩ := hn.fp.output
    refine ⟨X + (p + q),?_⟩
    rintro ⟨⟨x,i⟩,hi⟩
    change i ≤ n x at hi
    simp only [idx,s,bits_pair,eval_add,eval_X]
    exact Nat.add_le_add_left (Nat.add_le_add
      ((Nat.succ_le_succ (Nat.size_le_size hi)).trans (hp x)) (hq x i hi)) _
  have hk : Compiled o (fun t : SpaceBuild.Index n => bits t.val.1)
      (fun t => w t.val.1 t.val.2)
      (fun t => SpaceBuild.flagged n w t.val.1 (t.val.2+1)) := by
    apply ((hbody.reindex idx).param hsize).congr
    intro t
    simp only [idx,s,step,SpaceBuild.flagged,w,Function.iterate_succ_apply']
  have hs : Typed o (fun x => s x (n x)) := Compiled.loop hn.bound hstart hk
  exact hs.post FP.id.snd.snd (hsize.reindex (fun x => ⟨(x,n x),le_rfl⟩))

end Typed

theorem Relative.compile (h : Relative o f) : Typed o f := by
  induction h with
  | fp h => exact .plain h
  | query => exact .query _
  | comp _ hf ih ik =>
    exact Compiled.trans ik ((Compiled.reindex ih _).param hf.output)
  | pair _ _ ih ik => exact ih.pair ik
  | iterate hn _ _ q hq ih ik => exact .iterate hn ih ik q hq

theorem Relative.raw {f : Word → B} (h : Relative o f) :
    Compiled o List.length id (fun w => Width.code (f w)) := by
  have hi : Build List.length (fun w : Word => w) Width.code := FP.id.raw
  have hs : Stack.Small List.length (fun w : Word => bits w) :=
    ⟨C 2*X,fun w => by simp [bits_word]⟩
  exact (Compiled.plain hi).trans (Compiled.param h.compile hs)

theorem Relative.machine {f : Word → Bool} (h : Relative o f) :
    Ask.Polytime o (fun w => [f w]) := h.raw.polytime

theorem Relative.polytime {f : Word → Word} (h : Relative o f) :
    Ask.Polytime o f := by
  have hb := h.raw.congr (fun w => code_binary (f w))
  exact (hb.trans (.plain (Build.id hb.output).unbinary)).polytime

end PlanarHgas.BitModel
