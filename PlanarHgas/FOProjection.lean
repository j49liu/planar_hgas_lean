import PlanarHgas.FOUniform

/-! Numeric formulas for the projection. This syntax has no input-bit
test and no oracle predicate. Free variables are the input length,
the output position and, for a copy wire, the input position. -/

namespace PlanarHgas.Circuits.FO

open FixedField BitWords

def numeric : Context ℕ := ⟨fun n => List.replicate n false, {id}⟩

inductive Index : {A : Type} → Context A → (A → Prop) → Prop
  | eq {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Index Γ (fun a => f a = g a)
  | lt {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Index Γ (fun a => f a < g a)
  | bit {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Index Γ (fun a => (f a).testBit (g a) = true)
  | not {A : Type} {Γ : Context A} {p} :
      Index Γ p → Index Γ (fun a => ¬p a)
  | and {A : Type} {Γ : Context A} {p q} :
      Index Γ p → Index Γ q → Index Γ (fun a => p a ∧ q a)
  | ex {A : Type} {Γ : Context A} (k : ℕ) {p : A → ℕ → Prop} :
      Index Γ.up (fun ai => p ai.1 ai.2) →
      Index Γ (fun a => ∃ i < capacity (Γ.input a) k, p a i)

variable {A : Type} {Γ : Context A} {P Q : A → Prop}

theorem Index.congr (h : Index Γ P) (he : ∀ a, P a ↔ Q a) : Index Γ Q :=
  (show P = Q from funext fun a => propext (he a)) ▸ h

theorem Tuples.index (h : Tuples (fun _ => False) Γ P)
    (hb : ∀ a i, bitAt (Γ.input a) i = false) : Index Γ P := by
  induction h with
  | eq h k => exact .eq h k
  | lt h k => exact .lt h k
  | bit h k => exact .bit h k
  | read h => exact (Index.lt h h).congr (fun _ => by simp [hb])
  | not _ ih => exact (ih hb).not
  | and _ _ ih ik => exact (ih hb).and (ik hb)
  | ex k _ ih => exact .ex k (ih (fun a => hb a.1))
  | oracle h _ _ => exact (Index.lt h h).congr (fun _ => by simp)

private theorem blank (n i : ℕ) : bitAt (numeric.input n) i = false := by
  by_cases h : i < n <;> simp [bitAt,numeric,h]

private theorem base (n : ℕ) : Scoped numeric 1 n := by
  rintro _ (rfl : _ = id)
  simp only [capacity,numeric,List.length_replicate,id_eq,pow_one]
  exact Nat.size_le.mp (by omega)

private theorem cap_exists (d : ℕ) :
    ∃ k, ∀ n, FixedField.size d (pad n) < capacity (numeric.input n) k := by
  have hn : Term numeric id := .var rfl
  obtain ⟨k,hk⟩ := (((pad_bound_def hn 128).add (.const 1)).mul (.const (4*(d+1)))).cap 1
  refine ⟨k,fun n => lt_of_le_of_lt ?_ (hk n (base n))⟩
  exact Nat.mul_le_mul_right (4*(d+1)) (Nat.succ_le_succ (pad_le n))

theorem projection (d : ℕ) :
    ∃ (k : ℕ) (len one zero : ℕ × ℕ → Prop) (copy : (ℕ × ℕ) × ℕ → Prop),
      Index numeric.up len ∧ Index numeric.up one ∧ Index numeric.up zero ∧
      Index numeric.up.up copy ∧
      ∀ n, FixedField.size d (pad n) < capacity (numeric.input n) k ∧
        (∀ j < capacity (numeric.input n) k, len (n,j) ↔ j = FixedField.size d (pad n)) ∧
        ∀ j < FixedField.size d (pad n),
          (one (n,j) ↔ wire d n j = .fixed true) ∧
          (zero (n,j) ↔ wire d n j = .fixed false) ∧
          ∀ i : Fin n, copy ((n,j),i.val) ↔ wire d n j = .source i := by
  obtain ⟨k,hk⟩ := cap_exists d
  have hn : Term numeric id := .var rfl
  let O : Language := fun _ => False
  have hl := gas_length_def (O := O) d hn.fst .snd
  have ho := gas_mark_def (O := O) d hn.fst .snd (s := fun _ => none) (Or.inl (fun _ => rfl))
  have hc := gas_mark_def (O := O) d hn.fst.fst Term.snd.fst
    (s := fun a => some a.2) (Or.inr ⟨_,.snd,fun _ => rfl⟩)
  have hz : Form O numeric.up (fun a => ¬ Position.mark d a.1 a.2 none ∧
      ∀ i < a.1, ¬ Position.mark d a.1 a.2 (some i)) := by
    apply ho.not.and
    have he : Form O numeric.up (fun a => ∀ i ≤ a.1, i < a.1 →
        ¬ Position.mark d a.1 a.2 (some i)) := by
      apply Form.all hn.fst
      exact (Form.lt .snd hn.fst.fst).imp hc.not
    exact he.congr (fun a => ⟨fun h i hi => h i hi.le hi,fun h i _ => h i⟩)
  obtain ⟨_,hl,el⟩ := hl.bare.tuples (1+k)
  obtain ⟨_,ho,eo⟩ := ho.bare.tuples (1+k)
  obtain ⟨_,hz,ez⟩ := hz.bare.tuples (1+k)
  obtain ⟨_,hc,ec⟩ := hc.bare.tuples (1+k+1)
  refine ⟨k,_,_,_,_,hl.index (fun a => blank a.1),ho.index (fun a => blank a.1),
    hz.index (fun a => blank a.1),hc.index (fun a => blank a.1.1),fun n => ⟨hk n,?_,?_⟩⟩
  · exact fun j hj => (el _ ((base n).extend hj)).trans Position.lengthRule_iff
  · intro j hj
    have hw := (base n).extend (hj.trans (hk n))
    refine ⟨(eo _ hw).trans ((Position.one_iff d n j).trans (and_iff_right hj)),
      (ez _ hw).trans (Position.zero_iff hj),fun i => ?_⟩
    have hi := i.isLt.trans (base n id rfl)
    exact (ec _ (hw.extend (i := 1) hi)).trans
      ((Position.source_iff d n j i).trans (and_iff_right hj))

end PlanarHgas.Circuits.FO
