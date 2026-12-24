import PlanarHgas.DArithmetic
import PlanarHgas.DOracle
import PlanarHgas.SpaceCounting

/-! A stack simulation of the deterministic counting levels.
An iteration retains the original input, a binary counter and the current
state. The bound on the peak size of the body therefore applies at every
iteration. For a majority instruction we encode the parameter as a binary
word and use the counting loop on that word. -/

namespace PlanarHgas.BitModel
open BitWords Stack Polynomial
open scoped Classical

variable {A B : Type} [Width A] [Width B] {d : ℕ} {f : A → B}
  {o : Word → Bool}

/-- The deterministic program may pass answers from one query to later ones. -/
theorem Relative.dtime (h : Relative o f) (ho : DTime d o) : DTime d f := by
  induction h with
  | fp h => exact .fp h
  | query => exact ho
  | comp _ _ ih ik => exact ih.comp ik
  | pair _ _ ih ik => exact ih.pair ik
  | iterate hn _ _ q hq ih ik => exact .iterate hn ih ik q hq

theorem OracleLevel.dtime (h : OracleLevel d o) : DTime d o := by
  induction h with
  | base hf => exact .fp hf
  | succ _ hk hg he ih =>
    exact (DTime.majority hk (hg.dtime ih)).congr
      (fun w => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,he]))

theorem OracleTime.dtime (h : OracleTime d f) : DTime d f := by
  obtain ⟨o,ho,hf⟩ := h
  exact hf.dtime ho.dtime

theorem dtime_iff_oracleTime : DTime d f ↔ OracleTime d f :=
  ⟨DTime.oracle,OracleTime.dtime⟩

/-- The loop count may be large. We use only the polynomial bound on its
binary length from the computation of the clock. -/
theorem FS.iterate {n : A → ℕ} {z : A → B} {g : A × B → B}
    (hn : FP n) (hz : FS z) (hg : FS g) (q : ℕ[X])
    (hq : ∀ x k, k ≤ n x → bits ((fun y => g (x,y))^[k] (z x)) ≤ q.eval (bits x)) :
    FS (fun x => (fun y => g (x,y))^[n x] (z x)) := by
  let s (x : A) (i : ℕ) := (x,i,(fun y => g (x,y))^[i] (z x))
  let w (x : A) (i : ℕ) := Width.code (s x i)
  have h₀ : FS (fun x => s x 0) := FP.id.fs.pair ((FP.const 0).fs.pair hz)
  have hstart : SpaceBuild bits Width.code (fun x => SpaceBuild.flagged n w x 0) :=
    SpaceBuild.append ((FP.const 0).nlt hn).fs h₀
  let step (t : A × ℕ × B) := (t.1,t.2.1 + 1,g (t.1,t.2.2))
  have hstep : FS step := FP.id.fst.fs.pair
    ((FP.id.snd.fst.nadd (.const 1)).fs.pair (hg.pre (FP.id.fst.pair FP.id.snd.snd)))
  have hbody : SpaceBuild bits Width.code (fun t : A × ℕ × B =>
      decide (t.2.1 + 1 < n t.1) :: Width.code (step t)) :=
    SpaceBuild.append ((FP.id.snd.fst.nadd (.const 1)).nlt (hn.comp FP.id.fst)).fs hstep
  let idx (t : SpaceBuild.Index n) := s t.val.1 t.val.2
  have hsize : Stack.Small (fun t : SpaceBuild.Index n => bits t.val.1)
      (fun t => bits (idx t)) := by
    obtain ⟨p,hp⟩ := hn.output
    refine ⟨X + (p + q),?_⟩
    rintro ⟨⟨x,i⟩,hi⟩
    change i ≤ n x at hi
    have his : i.size ≤ (n x).size := Nat.size_le.mpr (hi.trans_lt (Nat.size_le.mp le_rfl))
    simp only [idx,s,bits_pair,eval_add,eval_X]
    exact Nat.add_le_add_left (Nat.add_le_add
      ((Nat.succ_le_succ his).trans (hp x)) (hq x i hi)) _
  have hk : SpaceBuild (fun t : SpaceBuild.Index n => bits t.val.1)
      (fun t => w t.val.1 t.val.2)
      (fun t => SpaceBuild.flagged n w t.val.1 (t.val.2+1)) := by
    apply ((hbody.reindex idx).param hsize).congr
    intro t
    simp only [idx,s,step,SpaceBuild.flagged,w,Function.iterate_succ_apply']
  have hs : FS (fun x => s x (n x)) := SpaceBuild.loop hstart hk
  exact hs.post FP.id.snd.snd (hsize.reindex (fun x => ⟨(x,n x),le_rfl⟩))

theorem DTime.fs (h : DTime d f) : FS f := by
  induction h with
  | fp hf => exact hf.fs
  | comp _ hf ih ik =>
    exact SpaceBuild.trans ik ((SpaceBuild.reindex ih _).param hf.output)
  | pair _ _ ih ik => exact ih.pair ik
  | iterate hn _ _ q hq ih ik => exact .iterate hn.fp ih ik q hq
  | @majority d A _ _ k g hk _ ih =>
    obtain ⟨enc,dec,hen,hde,he⟩ := Codec.roundtrip (A := A)
    have hbranch := ih.pre ((hde.comp FP.id.fst).pair FP.id.snd)
    have hcount := (CountingSpace.count hbranch (hk.compFP hde)).pre hen
    simpa only [he] using hcount

theorem DTime.pspace_of_iff {P : Word → Prop} (h : DTime d o)
    (he : ∀ w, o w = true ↔ P w) : Graph.PSPACE P := by
  have hi : Build List.length (fun w : Word => w) Width.code := FP.id.raw
  have hs : Stack.Small List.length (fun w : Word => bits w) :=
    ⟨C 2*X,fun w => by simp [bits_word]⟩
  exact Graph.pspace_of_space (hi.space.trans (SpaceBuild.param h.fs hs)) he

theorem DTime.pspace (h : DTime d o) : Graph.PSPACE (fun w => o w = true) :=
  h.pspace_of_iff (fun _ => Iff.rfl)

theorem OracleTime.pspace_of_iff {P : Word → Prop} (h : OracleTime d o)
    (he : ∀ w, o w = true ↔ P w) : Graph.PSPACE P :=
  h.dtime.pspace_of_iff he

theorem OracleTime.pspace (h : OracleTime d o) : Graph.PSPACE (fun w => o w = true) :=
  h.dtime.pspace

end PlanarHgas.BitModel
