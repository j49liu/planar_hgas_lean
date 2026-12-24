import PlanarHgas.FOTuples

/-! Uniform tree circuits. A single schema generates the actual circuit
at every length. Its free numerical variables are the input length and
the port indices of the enclosing gates. A quantifier expands into an
OR gate indexed by tuples. An oracle gate uses its exact ordered arity. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField Polynomial

abbrev Family (A : Type) := A → ∀ n, Circuit Unit n

def readGate (i n : ℕ) : Circuit Unit n :=
  if h : i < n then .input ⟨i,h⟩ else .const false

def orGate (k : ℕ) {A : Type} (D : Family (A × ℕ)) : Family A := fun a n =>
  .fan .any ((2^(n.size+1))^k) (fun i => D (a,i.val) n)

def query {A : Type} (f : A → ℕ) (D : Family (A × ℕ)) : Family A := fun a n =>
  .fan (.extra ()) (f a) (fun i => D (a,i.val) n)

inductive Schema : {A : Type} → Context A → Family A → Prop
  | eq {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Schema Γ (fun a _ => .const (decide (f a = g a)))
  | lt {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Schema Γ (fun a _ => .const (decide (f a < g a)))
  | bit {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Schema Γ (fun a _ => .const ((f a).testBit (g a)))
  | read {A : Type} {Γ : Context A} {f} :
      Name Γ f → Schema Γ (fun a n => readGate (f a) n)
  | neg {A : Type} {Γ : Context A} {C} :
      Schema Γ C → Schema Γ (fun a n => .neg (C a n))
  | and {A : Type} {Γ : Context A} {C D} :
      Schema Γ C → Schema Γ D →
      Schema Γ (fun a n => .fan .all 2 (fun i => if i.val = 0 then C a n else D a n))
  | any {A : Type} {Γ : Context A} (k : ℕ) {D} :
      Schema Γ.up D → Schema Γ (orGate k D)
  | oracle {A : Type} {Γ : Context A} {f D} :
      Name Γ f → Schema Γ.up D → Schema Γ (query f D)

variable {A : Type} {Γ : Context A} {O L : Language} {P Q : A → Prop}
  {C D : Family A} {f : A → ℕ}

private theorem readGate_eval (i : ℕ) (w : Word) :
    Circuits.eval (fun _ => O) w (readGate i w.length) = bitAt w i := by
  unfold readGate
  split
  · rfl
  · rename_i h
    simp [Circuits.eval,bitAt,List.getElem?_eq_none (le_of_not_gt h)]

noncomputable def output (O : Language) (Γ : Context A) (C : Family A) (a : A) :=
  Circuits.eval (fun _ => O) (Γ.input a) (C a (Γ.input a).length)

private theorem neg_eval (a : A) :
    output O Γ (fun a n => .neg (C a n)) a = true ↔ ¬ output O Γ C a = true := by
  simp [output,Circuits.eval]

private theorem and_eval (a : A) :
    output O Γ (fun a n => .fan .all 2 (fun i => if i.val = 0 then C a n else D a n)) a = true ↔
      output O Γ C a = true ∧ output O Γ D a = true := by
  simp [output,Circuits.eval,Op.eval,Fin.forall_fin_two]

private theorem any_eval (a : A) (k : ℕ) (D : Family (A × ℕ)) :
    output O Γ (orGate k D) a = true ↔
    ∃ i < capacity (Γ.input a) k, output O Γ.up D (a,i) = true := by
  simp only [output,orGate,Circuits.eval,Op.eval,decide_eq_true_eq]
  exact ⟨fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩

private noncomputable def ports (O : Language) (Γ : Context A) (f : A → ℕ)
    (D : Family (A × ℕ)) (a : A) : Word :=
  List.ofFn (fun i : Fin (f a) => output O Γ.up D (a,i.val))

private theorem query_eval (a : A) (D : Family (A × ℕ)) :
    output O Γ (query f D) a = true ↔ O (ports O Γ f D a) := by
  simp only [output,query,Circuits.eval,Op.eval,decide_eq_true_eq]
  rfl

theorem Tuples.schema (h : Tuples O Γ P) :
    ∃ C : Family A, Schema Γ C ∧ ∀ a, output O Γ C a = true ↔ P a := by
  induction h with
  | eq h g => exact ⟨_,.eq h g,fun a => by simp [output,Circuits.eval]⟩
  | lt h g => exact ⟨_,.lt h g,fun a => by simp [output,Circuits.eval]⟩
  | bit h g => exact ⟨_,.bit h g,fun _ => Iff.rfl⟩
  | read h => exact ⟨_,.read h,fun a => by simp [output,readGate_eval]⟩
  | not _ ih =>
    obtain ⟨C,hC,he⟩ := ih
    exact ⟨_,hC.neg,fun a => neg_eval a |>.trans (not_congr (he a))⟩
  | and _ _ ih ik =>
    obtain ⟨C,hC,he⟩ := ih
    obtain ⟨D,hD,hi⟩ := ik
    exact ⟨_,hC.and hD,fun a => and_eval a |>.trans (and_congr (he a) (hi a))⟩
  | ex k _ ih =>
    obtain ⟨C,hC,he⟩ := ih
    exact ⟨_,.any k hC,fun a => (any_eval a k C).trans
      (exists_congr fun i => and_congr Iff.rfl (he (a,i)))⟩
  | @oracle A Γ w h _ ih =>
    obtain ⟨D,hD,he⟩ := ih
    refine ⟨_,.oracle h hD,fun a => (query_eval a D).trans ?_⟩
    have hv : ports O Γ (fun a => (w a).length) D a = w a := by
      apply List.ext_getElem
      · simp [ports]
      intro j _ hj
      simp only [ports,List.getElem_ofFn]
      exact Bool.eq_iff_iff.mpr (by simpa [bitAt,hj] using he (a,j))
    rw [hv]

theorem Schema.tuples (h : Schema Γ C) (O : Language) :
    Tuples O Γ (fun a => output O Γ C a = true) := by
  induction h with
  | eq h g => exact (Tuples.eq h g).congr (fun _ => by simp [output,Circuits.eval])
  | lt h g => exact (Tuples.lt h g).congr (fun _ => by simp [output,Circuits.eval])
  | bit h g => exact .bit h g
  | read h => exact (Tuples.read h).congr (fun _ => by simp [output,readGate_eval])
  | neg _ ih => exact ih.not.congr (fun a => (neg_eval a).symm)
  | and _ _ ih ik => exact (ih.and ik).congr (fun a => (and_eval a).symm)
  | @any A Γ k D _ ih =>
    exact (Tuples.ex (p := fun a i => output O Γ.up D (a,i) = true) k ih).congr
      (fun a => (any_eval a k D).symm)
  | @oracle A Γ f D h _ ih =>
    have hl : Name Γ (fun a => (ports O Γ f D a).length) := by simpa [ports] using h
    have hb : Tuples O Γ.up (fun a => bitAt (ports O Γ f D a.1) a.2 = true) := by
      apply ((Tuples.lt .snd h.fst).and ih).congr
      rintro ⟨a,i⟩
      by_cases hi : i < f a <;> simp [ports,bitAt,hi]
    exact (Tuples.oracle (w := ports O Γ f D) hl hb).congr (fun a => (query_eval a D).symm)

theorem Schema.independent (h : Schema Γ C) (a b : A)
    (he : ∀ f ∈ Γ.vars, f a = f b) (n : ℕ) : C a n = C b n := by
  have hh {A : Type} {Γ : Context A} {f} (h : Name Γ f) {a b}
      (he : ∀ g ∈ Γ.vars, g a = g b) : f a = f b := by
    cases h with
    | var h => exact he _ h
    | const _ => rfl
  have hu {A : Type} {Γ : Context A} {a b} (he : ∀ g ∈ Γ.vars, g a = g b) (i : ℕ) :
      ∀ g ∈ Γ.up.vars, g (a,i) = g (b,i) := by
    rintro _ (⟨g,rfl⟩|hf)
    · exact he _ g.property
    · rw [Set.mem_singleton_iff.mp hf]
  induction h with
  | eq h g | lt h g | bit h g => simp [hh h he,hh g he]
  | read h => simp only [hh h he]
  | neg _ ih => simp only [ih a b he]
  | and _ _ ih ik => simp [ih a b he,ik a b he]
  | any k _ ih =>
    unfold orGate
    congr 1
    funext i
    exact ih _ _ (hu he _)
  | oracle h _ ih =>
    unfold query
    rw [hh h he]
    congr 1
    funext i
    exact ih _ _ (hu he _)

end PlanarHgas.Circuits.FO
