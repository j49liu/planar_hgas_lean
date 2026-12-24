import PlanarHgas.StackGraph
import PlanarHgas.FPIterate

/-! Simulate a finite control graph by a typed bit program. Each graph step
increases the width of the active stack list by at most two. The simulation
also works without an a priori bound on the number of active stacks. -/

namespace PlanarHgas.Stack.Graph
open BitModel BitWords Polynomial

private abbrev Store := List Word
private abbrev State := ℕ × Store

private theorem action_fp (op : Op) : FP (action op) := by
  have same : FP (fun xs : Store => ((none : Option Bool), xs)) :=
    (FP.const none).pair FP.id
  have htop : FP (fun t : Store × Word × Store => ((none : Option Bool), t.1)) :=
    same.comp FP.id.fst
  cases op with
  | nop => exact same
  | new => exact same.comp ((FP.const []).cons FP.id)
  | free =>
    have h := FP.id.snd.fst.uncons.option (same.comp FP.id.snd.snd) (htop.comp FP.id.fst)
    apply (FP.id.uncons.option same h).congr
    rintro (_|⟨(_|⟨b,x⟩),xs⟩) <;> rfl
  | swap =>
    have h : FP (fun t : (Store × Word × Store) × Word × Store =>
        ((none : Option Bool), t.2.1 :: t.1.2.1 :: t.2.2)) :=
      same.comp (FP.id.snd.fst.cons (FP.id.fst.snd.fst.cons FP.id.snd.snd))
    apply (FP.id.uncons.option same (FP.id.snd.snd.uncons.option htop h)).congr
    rintro (_|⟨x,(_|⟨y,xs⟩)⟩) <;> rfl
  | push b =>
    have h : FP (fun t : Store × Word × Store => ((none : Option Bool), (b::t.2.1)::t.2.2)) :=
      same.comp (((FP.const b).cons FP.id.snd.fst).cons FP.id.snd.snd)
    apply (FP.id.uncons.option same h).congr
    rintro (_|⟨x,xs⟩) <;> rfl
  | pop =>
    have h : FP (fun t : (Store × Word × Store) × Bool × Word =>
        (some t.2.1, t.2.2 :: t.1.2.2)) :=
      FP.id.snd.fst.some.pair (FP.id.snd.snd.cons FP.id.fst.snd.snd)
    apply (FP.id.uncons.option same (FP.id.snd.fst.uncons.option htop h)).congr
    rintro (_|⟨(_|⟨b,x⟩),xs⟩) <;> rfl

private theorem perform_fp (d : ℕ) (op : Op) : FP (perform d op) := by
  have h := (action_fp op).comp (FP.id.drop (.const d))
  exact h.fst.pair ((FP.id.take (.const d)).append h.snd)

private theorem action_width (op : Op) (xs : Store) :
    bits (action op xs).2 ≤ bits xs + 2 := by
  cases op <;> rcases xs with _|⟨(_|⟨b,x⟩),(_|⟨y,ys⟩)⟩ <;> simp [action] <;> omega

private theorem perform_width (d : ℕ) (op : Op) (xs : Store) :
    bits (perform d op xs).2 ≤ bits xs + 2 := by
  change bits (xs.take d ++ (action op (xs.drop d)).2) ≤ _
  rw [bits_append]
  have h := action_width op (xs.drop d)
  have he : bits (xs.take d) + bits (xs.drop d) = bits xs := by
    rw [← bits_append,List.take_append_drop]
  omega

variable {L : Type} (p : L → Instr L)

private theorem iter_width (x : L × Store) (k : ℕ) :
    bits (((step p)^[k] x).2) ≤ bits x.2 + 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize he : (step p)^[k] x = y at ih ⊢
    unfold step
    cases p y.1 with
    | halt => dsimp; omega
    | act d op next =>
      exact (perform_width d op y.2).trans (by omega)

private def encode (c : L → ℕ) (x : L × Store) : State := (c x.1,x.2)

private theorem branch_fp (c : L → ℕ) (l : L) :
    FP (fun xs : Store => encode c (step p (l,xs))) := by
  simp only [step,encode]
  cases p l with
  | halt => exact (FP.const (c l)).pair FP.id
  | act d op next =>
    have hn : FP (fun t : Option Bool => c (next t)) := by
      apply (FP.id.option (.const (c (next none)))
        (FP.id.snd.cond (.const (c (next (some true)))) (.const (c (next (some false)))))).congr
      rintro (_|(_|_)) <;> rfl
    have h := perform_fp d op
    exact (hn.comp h.fst).pair h.snd

private theorem dispatch (c : L → ℕ) (hc : Function.Injective c) (s : Finset L) :
    ∃ f : State → State, FP f ∧ ∀ l ∈ s, ∀ xs, f (c l,xs) = encode c (step p (l,xs)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, FP.id, by simp⟩
  | @insert l s hl ih =>
    obtain ⟨f,hf,he⟩ := ih
    have ht : FP (fun t : State => decide (t.1 = c l)) := FP.id.fst.neq (.const _)
    refine ⟨_,ht.cond ((branch_fp p c l).comp FP.id.snd) hf,?_⟩
    intro j hj xs
    by_cases h : j = l
    · subst j; simp
    · have hne := hc.ne h
      simp [hne,he j ((Finset.mem_insert.mp hj).resolve_left h) xs]

private theorem clock_fp (q : ℕ[X]) : FP (fun w : Word => q.eval w.length) := by
  induction q using Polynomial.induction_on with
  | C a => simp only [eval_C]; exact .const _
  | add p q hp hq => exact (hp.nadd hq).congr (fun _ => (eval_add ..).symm)
  | monomial i a ih =>
    apply (ih.nmul FP.id.length).congr
    intro w
    rw [pow_succ,← mul_assoc]; simp only [eval_mul,eval_X]

/-- Label dispatch is a finite conditional. Evaluation of an instruction,
including a change of the number of stacks, is a bit program. -/
theorem simulate [Finite L] (start : L) (q : ℕ[X]) :
    FP (fun w : Word => ((step p)^[q.eval w.length] (start,[w])).2) := by
  classical
  letI := Fintype.ofFinite L
  let c := fun l => (Fintype.equivFin L l).val
  have hc : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin L).injective
  obtain ⟨f,hf,he⟩ := dispatch p c hc Finset.univ
  let z := fun w : Word => (c start,[w])
  let g := fun x : Word × State => f x.2
  have hz : FP z := (FP.const _).pair (FP.id.cons (.const []))
  have hg : FP g := hf.comp FP.id.snd
  have hs (w : Word) (k : ℕ) :
      (fun y => g (w,y))^[k] (z w) = encode c ((step p)^[k] (start,[w])) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      exact he _ (Finset.mem_univ _) _
  have hq (w : Word) : q.eval w.length ≤ q.eval (bits w) := poly_mono q (length_le _)
  have hb (w : Word) (k : ℕ) (hk : k ≤ q.eval w.length) :
      bits ((fun y => g (w,y))^[k] (z w)) ≤
        (C (Fintype.card L) + (X+1) + C 2*q).eval (bits w) := by
    rw [hs,encode,bits_pair,eval_add,eval_add,eval_add,eval_X,eval_C,eval_one,eval_mul,eval_C]
    have hl (l : L) : bits (c l) ≤ Fintype.card L := by
      rw [bits_nat]
      exact Nat.lt_of_le_of_lt (Nat.size_le.mpr Nat.lt_two_pow_self) (Fintype.equivFin L l).isLt
    rw [Nat.add_assoc (Fintype.card L)]
    refine Nat.add_le_add (hl _) ((iter_width p (start,[w]) k).trans ?_)
    simp only [bits_cons,bits_nil,add_zero]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hk.trans (hq w))) _
  apply ((clock_fp q).iterate hz hg q _ hq hb).snd.congr
  intro w
  rw [hs]
  rfl

theorem Polytime.fp {f : Word → Word} (h : Polytime f) : FP f := by
  obtain ⟨L,hL,p,start,_,q,h⟩ := h
  letI := hL
  apply ((simulate p start q).uncons.option (.const []) FP.id.snd.fst).congr
  intro w
  obtain ⟨_,_,he,_⟩ := h w
  rw [he]
  rfl

theorem Decides.runsInP {P : Word → Prop} (h : Decides P) : RunsInP P := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,(hf.fp.uncons.option (.const false) FP.id.snd.fst).congr (fun _ => rfl),he⟩

theorem ManyOne.reduces {P Q : Word → Prop} (h : ManyOne P Q) : Reduces P Q := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.fp,he⟩

end PlanarHgas.Stack.Graph
