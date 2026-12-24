import PlanarHgas.FPGenGate

/-! Tables and sums on binary keys, in the same order as the
finite-index emitter. An absent key denotes register zero. -/

namespace PlanarHgas.BitModel.Builder
open Slp Polynomial

class EqFP (A : Type) [Width A] [DecidableEq A] : Prop where
  eq : FP (fun t : A × A => decide (t.1 = t.2))

instance : EqFP ℕ := ⟨FP.id.fst.neq FP.id.snd⟩

instance {A B : Type} [Width A] [Width B] [DecidableEq A] [DecidableEq B]
    [EqFP A] [EqFP B] : EqFP (A × B) where
  eq := by
    have h₁ : FP (fun x : (A × B) × A × B => decide (x.1.1 = x.2.1)) :=
      EqFP.eq.comp (FP.id.fst.fst.pair FP.id.snd.fst)
    have h₂ : FP (fun x : (A × B) × A × B => decide (x.1.2 = x.2.2)) :=
      EqFP.eq.comp (FP.id.fst.snd.pair FP.id.snd.snd)
    apply (h₁.cond h₂ (.const false)).congr
    rintro ⟨⟨a,b⟩,c,d⟩
    by_cases h : a = c <;> simp [h]

abbrev Dict (B : Type) := List (B × ℕ)

variable {A B : Type} [Width A] [Width B] [Frame A] [Frame B] [DecidableEq B] [EqFP B]

def get (k : B) : Dict B → ℕ
  | [] => 0
  | (i,v)::xs => if i = k then v else get k xs

omit [Frame B] [Width B] [EqFP B] in
theorem get_mem (k : B) (xs : Dict B) : get k xs = 0 ∨ (k,get k xs) ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    obtain ⟨j,v⟩ := a
    rw [get]
    split
    · subst j; exact Or.inr List.mem_cons_self
    exact ih.imp_right (List.mem_cons_of_mem _)

omit [Frame B] in
theorem get_fp : FP (fun t : B × Dict B => get t.1 t.2) := by
  let step := fun t : (B × Dict B) × (B × ℕ) × ℕ =>
    if t.2.1.1 = t.1.1 then t.2.1.2 else t.2.2
  have hs : FP step := by
    apply ((EqFP.eq.comp (FP.id.snd.fst.fst.pair FP.id.fst.fst)).cond
      FP.id.snd.fst.snd FP.id.snd.snd).congr
    simp [step]
  have he (t : B × Dict B) (xs : Dict B) : fold step t 0 xs = get t.1 xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change step (t,a,fold step t 0 xs) = _
      rw [ih,get]
  apply (FP.reduce FP.id.snd (.const 0) hs (X+1) ?_).congr (fun t => he t _)
  intro t xs hv
  rw [he,eval_add,eval_X,eval_one]
  rcases get_mem t.1 xs with h|h
  · rw [h]; exact Nat.succ_le_succ (Nat.zero_le _)
  exact (Nat.le_add_left _ _).trans ((bits_mem h).trans
    ((bits_suffix hv).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))))

theorem Safe.get {f : A → B} {g : A → Dict B} (hf : Safe f) (hg : Safe g) :
    Safe (fun x => Builder.get (f x) (g x)) := by
  refine ⟨get_fp.comp (hf.fp.pair hg.fp),?_⟩
  intro l w x h
  rcases get_mem (f x) (g x) with he|he
  · rw [he]; exact Nat.zero_le _
  exact ((hg.val h).2 _ he).2

def tabStep (f : B → Gen ℕ) (t : Unit × B × Dict B × Unit) : Gen ((B × ℕ) × Unit) := do
  let v ← f t.2.1
  pure ((t.2.1,v),())

def tab (xs : List B) (f : B → Gen ℕ) : Gen (Dict B) := do
  let r ← pass (tabStep f) () () xs
  pure r.1

def sumStep (f : B → Gen ℕ) (t : Unit × B × List Unit × ℕ) : Gen (Unit × ℕ) := do
  let v ← f t.2.1
  let z ← emit .add v t.2.2.2
  pure ((),z)

def summation (xs : List B) (f : B → Gen ℕ) : Gen ℕ := do
  let z ← nilWire
  let r ← pass (sumStep f) () z xs
  pure r.2

section
variable {D E : Type} [Width D] [Width E] [Frame D] [Frame E]

omit [DecidableEq B] [EqFP B] in
theorem pass_with {keys : A → List B} {z : A → E}
    {f : A → Unit × B × List D × E → Gen (D × E)}
    (hi : Safe keys) (hz : Safe z)
    (hf : Build (fun t : A × B × List D × E => f t.1 ((),t.2))) :
    Build (fun x => pass (f x) () (z x) (keys x)) := by
  have he (x : A) (ks : List B) :
      pass (fun t : A × B × List D × E => f t.1 ((),t.2)) x (z x) ks =
        pass (f x) () (z x) ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih => rw [pass,pass,ih]
  have h := (pass_build hf).comp (Safe.id.pair (hi.pair hz))
  simp only [he] at h
  exact h

omit [DecidableEq B] [EqFP B] in
theorem tab_build {xs : A → List B} {f : A → B → Gen ℕ}
    (hx : Safe xs) (hf : Build (fun t : A × B => f t.1 t.2)) :
    Build (fun a => tab (xs a) (f a)) := by
  have h : Build (fun t : A × B × Dict B × Unit => tabStep (f t.1) ((),t.2)) :=
    (hf.comp (Safe.id.fst.pair Safe.id.snd.fst)).map
      ((Safe.id.fst.snd.fst.pair Safe.id.snd).pair Safe.unit)
  exact (pass_with (f := fun a => tabStep (f a)) hx Safe.unit h).map Safe.id.snd.fst

omit [DecidableEq B] [EqFP B] in
theorem sum_build {xs : A → List B} {f : A → B → Gen ℕ}
    (hx : Safe xs) (hf : Build (fun t : A × B => f t.1 t.2)) :
    Build (fun a => summation (xs a) (f a)) := by
  have h : Build (fun t : A × B × List Unit × ℕ => sumStep (f t.1) ((),t.2)) := by
    apply (hf.comp (Safe.id.fst.pair Safe.id.snd.fst)).seq
    exact (emit_build .add Safe.id.snd Safe.id.fst.snd.snd.snd).map (Safe.unit.pair Safe.id.snd)
  apply nil_build.seq
  have h' := h.comp (Safe.id.fst.fst.pair Safe.id.snd :
    Safe (fun t : (A × ℕ) × B × List Unit × ℕ => (t.1.1,t.2)))
  exact (pass_with (f := fun a : A × ℕ => sumStep (f a.1))
    (hx.comp Safe.id.fst) Safe.id.snd h').map Safe.id.snd.snd

end

end PlanarHgas.BitModel.Builder
