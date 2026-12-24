import PlanarHgas.SpaceBuild
import PlanarHgas.CHHierarchy
import PlanarHgas.FPReverseTaylor
import PlanarHgas.FPLogic

/-! Enumerate the branches of a counting gate. The two binary counters
store the current branch index and the number of prior accepting
branches. Each call of the subprogram returns before the next one
starts. -/

namespace PlanarHgas.BitModel
open BitWords Width Polynomial Stack Finset
open scoped Classical

variable {A B D : Type} [Width A] [Width B] [Width D]
  {f : A → B} {g : B → D}

def FS (f : A → B) := SpaceBuild bits code (fun x => code (f x))

theorem FP.fs (h : FP f) : FS f := h.build.space

theorem FS.pair {f' : A → D} (h : FS f) (k : FS f') : FS (fun x => (f x,f' x)) :=
  SpaceBuild.pair h k

theorem FS.pre (h : FS g) (k : FP f) : FS (fun x => g (f x)) :=
  k.build.space.trans ((SpaceBuild.reindex h f).param k.output)

theorem FS.post (h : FS f) (k : FP g) (hb : Stack.Small bits (fun x => bits (f x))) :
    FS (fun x => g (f x)) :=
  SpaceBuild.trans h ((k.build.space.reindex f).param hb)

private theorem fs_bool {f : A → Bool} {g : Bool → D} (hf : FS f) (hg : FP g) :
    FS (fun x => g (f x)) :=
  hf.post hg (.const 1)

private theorem fs_two {f g : A → Bool} (hf : FS f) (hg : FS g) :
    FS (fun x => f x && g x) :=
  (hf.pair hg).post (g := fun t : Bool × Bool => t.1 && t.2)
    ((FP.id.fst.cond FP.id.snd (.const false)).congr
      (fun ⟨b,c⟩ => by cases b <;> rfl)) (.const 2)

namespace CountingSpace

abbrev State (A : Type) := A × ℕ × ℕ

def advance (t : State A × Bool) : State A :=
  (t.1.1,t.1.2.1+1,t.1.2.2 + if t.2 then 1 else 0)

private theorem advance_fp : FP (advance (A := A)) :=
  FP.id.fst.fst.pair ((FP.id.fst.snd.fst.nadd (.const 1)).pair
    (FP.id.fst.snd.snd.nadd (FP.id.snd.cond (.const 1) (.const 0))))

def update (v : A × ℕ → Bool) (s : State A) : State A := advance (s,v (s.1,s.2.1))

private theorem update_fs {v : A × ℕ → Bool} (hv : FS v) : FS (update v) :=
  (FP.id.fs.pair (hv.pre (FP.id.fst.pair FP.id.snd.fst))).post advance_fp
    (Stack.Small.id.add (.const 1))

private theorem update_size (v : A × ℕ → Bool) :
    Stack.Small bits (fun s => bits (update v s)) :=
  (Stack.Small.id.add (.const 1)).trans
    (show Stack.Small (fun s => bits (s,v (s.1,s.2.1))) (fun s => bits (update v s)) from
      (show Stack.Small bits (fun t : State A × Bool => bits (advance t)) from
        advance_fp.output).reindex fun s => (s,v (s.1,s.2.1)))

noncomputable def state (v : A × ℕ → Bool) (x : A) (i : ℕ) : State A :=
  (x,i,votes i fun j => v (x,j) = true)

omit [Width A] in
private theorem state_zero (v : A × ℕ → Bool) (x : A) : state v x 0 = (x,0,0) := by
  simp [state,votes]

omit [Width A] in
private theorem state_succ (v : A × ℕ → Bool) (x : A) (i : ℕ) :
    update v (state v x i) = state v x (i+1) := by
  simp [update,state,advance,votes,sum_range_succ]

private theorem state_size (v : A × ℕ → Bool) {k : A → ℕ} (hk : Small k) :
    Stack.Small (fun t : SpaceBuild.Index (fun x => 2^k x) => bits t.val.1)
      (fun t => bits (state v t.val.1 t.val.2)) := by
  obtain ⟨p,hp⟩ := hk.bound
  refine ⟨X + p + p + C 4,?_⟩
  rintro ⟨⟨x,i⟩,hi⟩
  change i ≤ 2^k x at hi
  have hlim : 2^k x < 2^(k x+1) := by
    rw [pow_succ]
    have : 0 < 2^k x := by positivity
    omega
  have hv : votes i (fun j => v (x,j) = true) ≤ i := by
    unfold votes
    apply le_trans (b := ∑ _j ∈ range i, (1 : ℕ))
    · apply sum_le_sum
      intro j hj
      split <;> simp
    · simp
  have := Nat.size_le.mpr (hi.trans_lt hlim)
  have := Nat.size_le.mpr (hv.trans_lt (hi.trans_lt hlim))
  have := hp x
  simp only [state,eval_add,eval_C,eval_X,bits_pair,bits_nat]
  omega

private theorem flag {f : A → State A} (hf : FS f)
    (hb : Stack.Small bits (fun x => bits (f x))) {m : A → ℕ} (hm : FP m) :
    SpaceBuild bits code (fun a => decide ((f a).2.1 < m (f a).1) :: code (f a)) := by
  have ht : FP (fun t : State A => decide (t.2.1 < m t.1)) :=
    FP.id.snd.fst.nlt (hm.comp FP.id.fst)
  exact SpaceBuild.append (hf.post ht hb) hf

private theorem step_flag {v : A × ℕ → Bool} (hv : FS v) {m : A → ℕ} (hm : FP m) :
    SpaceBuild bits code (fun s : State A =>
      decide ((update v s).2.1 < m (update v s).1) :: code (update v s)) := by
  have ht : FP (fun t : State A => decide (t.2.1 < m t.1)) :=
    FP.id.snd.fst.nlt (hm.comp FP.id.fst)
  exact SpaceBuild.append ((update_fs hv).post ht (update_size v)) (update_fs hv)

theorem count [HasFuel A] {v : A × ℕ → Bool} (hv : FS v) {k : A → ℕ} (hk : Small k) :
    FS (fun x => decide (2^k x < 2 * votes (2^k x) (fun j => v (x,j) = true))) := by
  let m := fun x => 2^k x
  let s := fun x i => code (state v x i)
  have hm : FP m := hk.powTwo
  have h₀ : FP (fun x : A => state v x 0) :=
    (FP.id.pair ((FP.const 0).pair (.const 0))).congr (fun x => (state_zero v x).symm)
  have hstart : SpaceBuild bits code (fun a => SpaceBuild.flagged m s a 0) :=
    flag h₀.fs h₀.output hm
  have hsize := state_size v hk
  let idx := fun t : SpaceBuild.Index m => state v t.val.1 t.val.2
  have hstep : SpaceBuild (fun t : SpaceBuild.Index m => bits t.val.1)
      (fun t => s t.val.1 t.val.2)
      (fun t => SpaceBuild.flagged m s t.val.1 (t.val.2+1)) := by
    apply (((step_flag hv hm).reindex idx).param hsize).congr
    intro t
    simp only [idx,state_succ,SpaceBuild.flagged,s]
    rfl
  have h : FS (fun x => state v x (m x)) := SpaceBuild.loop hstart hstep
  have he : FP (fun t : State A => decide (t.2.1 < 2*t.2.2)) :=
    FP.id.snd.fst.nlt ((FP.const 2).nmul FP.id.snd.snd)
  exact h.post he (hsize.reindex (fun x => ⟨(x,m x),le_rfl⟩))

end CountingSpace

theorem CH.space_on {P : A → Prop} (h : CH P) [HasFuel B] {g : B → A} (hg : FP g) :
    ∃ v : B → Bool, FS v ∧ ∀ x, v x = true ↔ P (g x) := by
  induction h generalizing B with
  | leaf h => exact ⟨_,(h.comp hg).fs,fun _ => Iff.rfl⟩
  | not _ ih =>
    obtain ⟨v,hv,he⟩ := ih hg
    exact ⟨_,fs_bool hv FP.id.not,fun x => by simp [← he]⟩
  | and _ _ ih ik =>
    obtain ⟨v,hv,he⟩ := ih hg
    obtain ⟨w,hw,hf⟩ := ik hg
    exact ⟨_,fs_two hv hw,fun x => by simp [he,hf]⟩
  | @majority X _ k p hk _ ih =>
    have ht : FP (fun t : B × ℕ => (g t.1,t.2)) := (hg.comp FP.id.fst).pair FP.id.snd
    obtain ⟨v,hv,he⟩ := ih ht
    exact ⟨_,CountingSpace.count hv (hk.compFP hg),fun x => by simp [he]⟩

theorem CH.pspace {P : Word → Prop} (h : CH P) : Graph.PSPACE P := by
  obtain ⟨v,hv,he⟩ := h.space_on FP.id
  have hi : Build List.length (fun w : Word => w) code := FP.id.raw
  have hs : Stack.Small List.length (fun w : Word => bits w) :=
    ⟨C 2*X,fun w => by simp [bits_word]⟩
  exact Graph.pspace_of_space (hi.space.trans (SpaceBuild.param hv hs)) he

end PlanarHgas.BitModel
