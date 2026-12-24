import PlanarHgas.DirectPadding

/-! Source circuits with arbitrary gate addresses, repeated wires,
variable fan-in, and unrestricted sharing. Addresses and ports run
from 0 through a fixed polynomial in input length. The rank certificate
witnesses constant depth and is never queried by the reduction. -/

namespace PlanarHgas.Circuits.FO.Relative
open BitWords FixedField Serial Polynomial
open scoped Classical

structure Node where
  kind : Kind
  label : ℕ
  wire : ℕ → Option ℕ

structure Graph where
  bound : ℕ[X]
  depth : ℕ
  gate : ℕ → ℕ → Node
  out : ℕ → ℕ
  rank : ℕ → ℕ → ℕ
  rootBound : ∀ n, out n ≤ bound.eval n
  height : ∀ n i, rank n i ≤ depth
  child : ∀ n i j k, (gate n i).wire j = some k →
    j ≤ bound.eval n ∧ k ≤ bound.eval n ∧ rank n k < rank n i
  unary : ∀ n i, (gate n i).kind = .neg →
    ∃ k, ∀ j, (gate n i).wire j = if j = 0 then some k else none
  input : ∀ n i, (gate n i).kind = .input → (gate n i).label < n

namespace Graph
variable (g : Graph)

def facts : Facts := fun t n i j k =>
  let v := g.gate n i
  match t with
  | .output => i = g.out n
  | .one => v.kind = .fixed ∧ v.label = 1
  | .input => v.kind = .input ∧ v.label = k
  | .neg => v.kind = .neg
  | .all => v.kind = .all
  | .any => v.kind = .any
  | .maj => v.kind = .oracle
  | .edge => v.wire j = some k

def children (w : Word) (i : ℕ) (prev : ℕ → Bool) (j : ℕ) :=
  ((g.gate w.length i).wire j).map prev

noncomputable def step (w : Word) (prev : ℕ → Bool) (i : ℕ) : Bool :=
  let v := g.gate w.length i
  let s := present (slots (g.bound.eval w.length) (g.children w i prev))
  match v.kind with
  | .fixed => decide (v.label = 1)
  | .input => bitAt w v.label
  | .neg => decide (true ∉ s)
  | .all => decide (false ∉ s)
  | .any => decide (true ∈ s)
  | .oracle => decide (majority s)

noncomputable def value (w : Word) : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | d+1 => g.step w (value w d)

theorem value_eq (w : Word) (d : ℕ) (i : ℕ) (hi : g.rank w.length i < d) :
    g.value w (d+1) i = g.value w d i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    have hw : g.children w i (g.value w (d+1)) = g.children w i (g.value w d) := by
      funext j
      unfold children
      cases h : (g.gate w.length i).wire j with
      | none => rfl
      | some k =>
        have := (g.child _ _ _ _ h).2.2
        simp [ih k (by omega)]
    rw [value,step,hw]
    rfl

theorem fixed (w : Word) (i : ℕ) :
    g.value w (g.depth+1) i = g.step w (g.value w (g.depth+1)) i :=
  (g.value_eq w (g.depth+1) i (Nat.lt_succ_of_le (g.height _ _))).symm

def accepts (w : Word) := g.value w (g.depth+1) (g.out w.length) = true

/-- Equivalently, label the finitely many gate addresses by their
Boolean values and require each gate equation locally. -/
def assignment (w : Word) (x : ℕ → Bool) :=
  ∀ i ≤ g.bound.eval w.length, x i = g.step w x i

theorem assignment_eq (w : Word) (x : ℕ → Bool) (hx : g.assignment w x)
    (d : ℕ) (i : ℕ) (hi : i ≤ g.bound.eval w.length) (hr : g.rank w.length i < d) :
    g.value w d i = x i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    have hw : g.children w i (g.value w d) = g.children w i x := by
      funext j
      unfold children
      cases h : (g.gate w.length i).wire j with
      | none => rfl
      | some k =>
        have ht := (g.child _ _ _ _ h).2
        simp [ih k ht.1 (by omega)]
    rw [value,step,hw,hx i hi]
    rfl

theorem accepts_iff (w : Word) :
    g.accepts w ↔ ∃ x, g.assignment w x ∧ x (g.out w.length) = true := by
  refine ⟨fun h => ⟨g.value w (g.depth+1),fun i _ => g.fixed w i,h⟩,?_⟩
  rintro ⟨x,hx,he⟩
  exact (g.assignment_eq w x hx (g.depth+1) _ (g.rootBound _)
    (Nat.lt_succ_of_le (g.height _ _))).trans he

private theorem step_iff (w : Word) (prev : ℕ → Bool) (i : ℕ) :
    let s := present (slots (g.bound.eval w.length) (g.children w i prev))
    g.step w prev i = true ↔
      g.facts .one w.length i 0 0 ∨
      (∃ k ≤ w.length, g.facts .input w.length i 0 k ∧ bitAt w k = true) ∨
      (g.facts .neg w.length i 0 0 ∧ ¬ true ∈ s) ∨
      (g.facts .all w.length i 0 0 ∧ ¬ false ∈ s) ∨
      (g.facts .any w.length i 0 0 ∧ true ∈ s) ∨
      (g.facts .maj w.length i 0 0 ∧ majority s) := by
  intro s
  cases hk : (g.gate w.length i).kind <;> simp [step,facts,hk,s]
  exact fun _ => (g.input _ _ hk).le

private theorem child_iff (w : Word) (prev : ℕ → Bool) (i j : ℕ) (b : Bool) :
    g.children w i prev j = some b ↔
      ∃ k ≤ g.bound.eval w.length, g.facts .edge w.length i j k ∧ prev k = b := by
  rw [children,Option.map_eq_some_iff]
  exact ⟨fun ⟨k,hk,he⟩ => ⟨k,(g.child _ _ _ _ hk).2.1,hk,he⟩,
    fun ⟨k,_,hk,he⟩ => ⟨k,hk,he⟩⟩

private theorem bound_term {A : Type} {Γ : Context A} {n : A → ℕ}
    (hn : Name Γ n) (p : ℕ[X]) : Term Γ (fun a => p.eval (n a)) := by
  induction p using Polynomial.induction_on' with
  | add p q ih ik =>
    simp only [eval_add]
    exact ih.add ik
  | monomial i c =>
    simp only [eval_monomial]
    exact (Term.const c).mul (hn.term.pow i)

variable {O : Language}

private theorem value_test (hs : Implements O) (d : ℕ) {A : Type} {Γ : Context A}
    {i : A → ℕ} (hn : Name Γ (fun a => (Γ.input a).length)) (hi : Name Γ i) :
    Test g.facts O Γ (fun a => g.value (Γ.input a) d (i a) = true) := by
  induction d generalizing A with
  | zero => exact .base (.const _ _ (false = true))
  | succ d ih =>
    let f := fun a => g.children (Γ.input a) (i a) (g.value (Γ.input a) d)
    let m := fun a => g.bound.eval (Γ.input a).length
    have hm : Term Γ m := bound_term hn g.bound
    have hchild (b : Bool) : Test g.facts O Γ.up (fun a => f a.1 a.2 = some b) := by
      simp only [f,child_iff]
      apply Test.ex hm.fst
      apply (Test.ask .edge hn.fst.fst hi.fst.fst Name.snd.fst .snd).and
      have ht := ih hn.fst.fst Name.snd
      cases b
      · exact ht.not.congr (fun _ => by simp [Context.up])
      · exact ht
    have hmem (b : Bool) : Test g.facts O Γ
        (fun a => b ∈ present (slots (m a) (f a))) := by
      simp only [mem_present]
      exact Test.ex hm (hchild b)
    have htag (t) : Test g.facts O Γ (fun a => g.facts t (Γ.input a).length (i a) 0 0) :=
      .ask t hn hi (.const 0) (.const 0)
    simp only [value,step_iff]
    apply (htag .one).or
    apply Test.or
    · apply Test.ex hn.term
      exact (Test.ask .input hn.fst hi.fst (.const 0) .snd).and (.base (.read .snd))
    exact ((htag .neg).and (hmem true).not).or
      (((htag .all).and (hmem false).not).or
        (((htag .any).and (hmem true)).or
          ((htag .maj).and (Test.onPorts hs hm hchild))))

theorem accepts_test (hs : Implements O) : Test g.facts O root g.accepts := by
  have hn : Name root List.length := .var rfl
  have hi : Test g.facts O root.up (fun a => g.facts .output a.1.length a.2 0 0) :=
    .ask .output hn.fst .snd (.const 0) (.const 0)
  have hx : Test g.facts O root (fun w => ∃ i ≤ g.bound.eval w.length,
      g.facts .output w.length i 0 0 ∧ g.value w (g.depth+1) i = true) :=
    Test.ex (bound_term hn g.bound) (hi.and (g.value_test hs _ hn.fst .snd))
  exact hx.congr (fun w => by simp [facts,g.rootBound,accepts])

end Graph
end PlanarHgas.Circuits.FO.Relative
