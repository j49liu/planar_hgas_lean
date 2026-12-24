import PlanarHgas.OracleStack
import PlanarHgas.StackReverse
import PlanarHgas.Oracle

/-! Simulate a polynomially clocked oracle stack graph by a single
adaptive binary program, simultaneously for every oracle. Each simulated
step submits one word. Ordinary instructions ignore its reply. -/

namespace PlanarHgas.Stack.Ask
open BitModel Graph BitWords Polynomial
open private action_fp action_width clock_fp from PlanarHgas.StackReverse

private abbrev Store := List Word
private abbrev State := ℕ × Store

private theorem action_update (op : Op) :
    FP (fun t : Store × Bool => action (fun _ => t.2) op t.1) := by
  by_cases hop : op = .nop
  · subst op
    have hu : FP (fun t : (Store × Bool) × Word × Store => (t.1.2 :: t.2.1) :: t.2.2) :=
      (FP.id.fst.snd.cons FP.id.snd.fst).cons FP.id.snd.snd
    apply ((FP.const (none : Option Bool)).pair (FP.id.fst.uncons.option (.const []) hu)).congr
    rintro ⟨(_|⟨w,xs⟩),b⟩ <;> rfl
  · apply ((action_fp op).comp FP.id.fst).congr
    intro t
    cases op <;> first | rfl | contradiction

private theorem action_bits (o : Word → Bool) (op : Op) (xs : Store) :
    bits (action o op xs).2 ≤ bits xs + 2 := by
  cases op with
  | nop =>
    cases xs with
    | nil => simp [action,Graph.action]
    | cons w xs => simp [action,bits_word]; omega
  | _ => exact action_width _ _

variable {L : Type} (r : ℕ) (p : L → Instr L)

/-- Counting each stored bit as two units in the typed word encoding,
one oracle instruction increases the width by at most two units. -/
theorem state_width (o : Word → Bool) (x : L × Store) (k : ℕ) :
    bits (((step o r p)^[k] x).2) ≤ bits x.2 + 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (step o r p)^[k] x = y at ih ⊢
    rw [step]
    cases p y.1 with
    | halt => dsimp; omega
    | act d op next =>
      dsimp only
      split
      case isFalse => omega
      rw [bits_append]
      have hn := action_bits o op (y.2.drop d)
      have he : bits (y.2.take d) + bits (y.2.drop d) = bits y.2 := by
        rw [← bits_append,List.take_append_drop]
      omega

private def ask (x : L × Store) : Word :=
  match p x.1 with
  | .halt => []
  | .act d _ _ => (x.2.drop d)[0]?.getD []

private theorem query_spec (o : Word → Bool) (x : L × Store) :
    step (fun _ => o (ask p x)) r p x = step o r p x := by
  simp only [step,ask]
  cases p x.1 with
  | halt => rfl
  | act d op next =>
    have ha (xs : Store) : action (fun _ => o (xs[0]?.getD [])) op xs = action o op xs := by
      cases op <;> cases xs <;> rfl
    simp only [ha]

private def encode (c : L → ℕ) (x : L × Store) : State := (c x.1,x.2)

private theorem ask_fp (l : L) : FP (fun xs => ask p (l,xs)) := by
  simp only [ask]
  cases p l with
  | halt => exact .const []
  | act d _ _ => exact ((FP.id.drop (.const d)).getElem? (.const 0)).getD (.const [])

private theorem branch (c : L → ℕ) (l : L) :
    FP (fun t : Store × Bool => encode c (step (fun _ => t.2) r p (l,t.1))) := by
  simp only [step,encode]
  cases p l with
  | halt => exact (FP.const (c l)).pair FP.id.fst
  | act d op next =>
    have hn : FP (fun t : Option Bool => c (next t)) := by
      apply (FP.id.option (.const (c (next none)))
        (FP.id.snd.cond (.const (c (next (some true)))) (.const (c (next (some false)))))).congr
      rintro (_|(_|_)) <;> rfl
    have ha := (action_update op).comp ((FP.id.fst.drop (.const d)).pair FP.id.snd)
    have hs := (FP.id.fst.take (.const d)).append ha.snd
    exact (hn.comp ha.fst).pair (((hs.length.nle (.const r)).cond hs FP.id.fst).congr
      (fun _ => by simp))

private theorem dispatch (c : L → ℕ) (hc : Function.Injective c) (s : Finset L) :
    ∃ (a : State → Word) (f : State × Bool → State), FP a ∧ FP f ∧
      ∀ l ∈ s, ∀ xs o, f ((c l,xs),o (a (c l,xs))) = encode c (step o r p (l,xs)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,FP.const [],FP.id.fst,by simp⟩
  | @insert l s hl ih =>
    obtain ⟨a,f,ha,hf,he⟩ := ih
    have ht : FP (fun t : State => decide (t.1 = c l)) := FP.id.fst.neq (.const _)
    refine ⟨_,_,ht.cond ((ask_fp p l).comp FP.id.snd) ha,
      (ht.comp FP.id.fst).cond ((branch r p c l).comp (FP.id.fst.snd.pair FP.id.snd)) hf,?_⟩
    intro j hj xs o
    by_cases h : j = l
    · subst j; simp [query_spec]
    · have hne := hc.ne h
      simp [hne,he j ((Finset.mem_insert.mp hj).resolve_left h) xs o]

private def serialize (s : State) : Word := pack (natWord s.1 :: s.2)

private def parse (w : Word) : State :=
  let xs := (unpack w).getD []
  (magnitude (xs[0]?.getD []), xs.drop 1)

private theorem parse_serialize (s : State) : parse (serialize s) = s := by
  simp [serialize,parse,unpack_pack,magnitude_natWord]

private theorem serialize_fp : FP serialize :=
  pack_fp.comp ((FP.natWord.comp FP.id.fst).cons FP.id.snd)

private theorem parse_fp : FP parse := by
  have hp := unpack_fp.getD (.const [])
  exact (FP.magnitude.comp ((hp.getElem? (.const 0)).getD (.const []))).pair (hp.drop (.const 1))

private def top (w : Word) := ((parse w).2[0]?).getD []

private theorem top_fp : FP top := (parse_fp.snd.getElem? (.const 0)).getD (.const [])

private def first (w : Word) := w[0]?.getD false

private theorem first_fp : FP first := (FP.id.getElem? (.const 0)).getD (.const false)

theorem Machine.program (m : Machine) :
    ∃ (p : OracleProgram) (read : Word → Word), p.Bounded ∧ FP read ∧
      (∀ x, p.finish x = (read x)[0]?.getD false) ∧
      ∀ o w, read (p.config o w (p.rounds w)) = (m.run o w).2[0]?.getD [] := by
  classical
  letI := m.finite
  letI := Fintype.ofFinite m.Label
  let c := fun l => (Fintype.equivFin m.Label l).val
  have hc : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin m.Label).injective
  obtain ⟨a,f,ha,hf,he⟩ := dispatch m.registers m.code c hc Finset.univ
  let p : OracleProgram := {
    start := fun w => serialize (c m.start,[w])
    ask := fun w => a (parse w)
    update := fun t => serialize (f (parse t.1,t.2))
    finish := fun w => first (top w)
    rounds := fun w => m.clock.eval w.length
    start_fp := serialize_fp.comp ((FP.const _).pair (FP.id.cons (.const [])))
    ask_fp := ha.comp parse_fp
    update_fp := serialize_fp.comp (hf.comp ((parse_fp.comp FP.id.fst).pair FP.id.snd))
    finish_fp := first_fp.comp top_fp
    clock := ⟨clock_fp m.clock,m.clock,fun w => poly_mono _ (length_le w)⟩ }
  have hs (o : Word → Bool) (w : Word) (i : ℕ) :
      p.config o w i = serialize (encode c (m.state o w i)) := by
    unfold OracleProgram.config state
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      generalize (step o m.registers m.code)^[i] (m.start,[w]) = y
      obtain ⟨l,xs⟩ := y
      simp only [OracleProgram.advance,p,parse_serialize,encode]
      exact congrArg serialize (he l (Finset.mem_univ _) xs o)
  refine ⟨p,top,?_,top_fp,fun _ => rfl,fun o w => ?_⟩
  · obtain ⟨q,hq⟩ := serialize_fp.output
    refine ⟨q.comp (C (Fintype.card m.Label)+(X+1)+C 2*m.clock),fun o w i hi => ?_⟩
    rw [hs,eval_comp]
    apply (hq _).trans
    apply poly_mono
    have hl (l : m.Label) : bits (c l) ≤ Fintype.card m.Label := by
      rw [bits_nat]
      exact Nat.lt_of_le_of_lt (Nat.size_le.mpr Nat.lt_two_pow_self) (Fintype.equivFin m.Label l).isLt
    change i ≤ m.clock.eval w.length at hi
    rw [encode,bits_pair,eval_add,eval_add,eval_add,eval_X,eval_C,eval_one,eval_mul,eval_C]
    rw [Nat.add_assoc (Fintype.card m.Label)]
    refine Nat.add_le_add (hl _) ((state_width m.registers m.code o (m.start,[w]) i).trans ?_)
    simp only [bits_cons,bits_nil,add_zero]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hi.trans (poly_mono _ (length_le w)))) _
  · rw [hs,top,parse_serialize]
    rfl

end PlanarHgas.Stack.Ask
