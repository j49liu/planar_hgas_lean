import PlanarHgas.FOLiteral

/-! Finite-domain syntax. A k-tuple has k components, each with
one more bit than the length of the input in binary. With components
concatenated in binary this gives exactly the interval below capacity.
The sort of each bound variable is fixed in the formula. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField

def capacity (w : Word) (k : ℕ) := (2^(w.length.size+1))^k

theorem capacity_le (w : Word) (k : ℕ) : capacity w k ≤ ((w.length+w.length+1)*2)^k := by
  unfold capacity
  rw [pow_succ]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (pow_size_bound _)) _

inductive Tuples (O : Language) : {A : Type} → Context A → (A → Prop) → Prop
  | eq {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Tuples O Γ (fun a => f a = g a)
  | lt {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Tuples O Γ (fun a => f a < g a)
  | bit {A : Type} {Γ : Context A} {f g} :
      Name Γ f → Name Γ g → Tuples O Γ (fun a => (f a).testBit (g a) = true)
  | read {A : Type} {Γ : Context A} {f} :
      Name Γ f → Tuples O Γ (fun a => bitAt (Γ.input a) (f a) = true)
  | not {A : Type} {Γ : Context A} {p} :
      Tuples O Γ p → Tuples O Γ (fun a => ¬p a)
  | and {A : Type} {Γ : Context A} {p q} :
      Tuples O Γ p → Tuples O Γ q → Tuples O Γ (fun a => p a ∧ q a)
  | ex {A : Type} {Γ : Context A} (k : ℕ) {p : A → ℕ → Prop} :
      Tuples O Γ.up (fun ai => p ai.1 ai.2) →
      Tuples O Γ (fun a => ∃ i < capacity (Γ.input a) k, p a i)
  | oracle {A : Type} {Γ : Context A} {w : A → Word} :
      Name Γ (fun a => (w a).length) →
      Tuples O Γ.up (fun ai => bitAt (w ai.1) ai.2 = true) → Tuples O Γ (fun a => O (w a))

variable {A : Type} {Γ : Context A} {O L : Language} {f : A → ℕ} {P Q : A → Prop}

theorem Tuples.congr (h : Tuples O Γ P) (he : ∀ a, P a ↔ Q a) : Tuples O Γ Q :=
  (show P = Q from funext fun a => propext (he a)) ▸ h

theorem Tuples.bare (h : Tuples O Γ P) (hl : Term Γ (fun a => (Γ.input a).length)) :
    Bare O Γ P := by
  induction h with
  | eq h k => exact .eq h k
  | lt h k => exact .lt h k
  | bit h k => exact .bit h k
  | read h => exact .read h
  | not _ ih => exact (ih hl).not
  | and _ _ ih ik => exact (ih hl).and (ik hl)
  | oracle h _ ih => exact .oracle h (ih hl.fst)
  | @ex A Γ k p _ ih =>
    have ht : Bare O Γ.up (fun ai => ai.2 < capacity (Γ.input ai.1) k) := by
      apply (Value.snd.size.le (((hl.fst.value.size.add (.const 1)).mul (.const k)))).congr
      intro a
      rw [Nat.size_le,capacity,← pow_mul]
    apply Bare.ex ((((hl.add hl).add (.const 1)).mul (.const 2)).pow k) _ (ht.and (ih hl.fst))
    rintro a ⟨i,hi,he⟩
    exact ⟨i,hi.le.trans (capacity_le _ k),hi,he⟩

def Scoped (Γ : Context A) (k : ℕ) (a : A) : Prop :=
  ∀ f ∈ Γ.vars, f a < capacity (Γ.input a) k

private theorem cap_mono (w : Word) {i j : ℕ} (h : i ≤ j) : capacity w i ≤ capacity w j :=
  Nat.pow_le_pow_right (by positivity) h

theorem Scoped.extend {k : ℕ} {a : A} (h : Scoped Γ k a)
    {i j : ℕ} (hj : j < capacity (Γ.input a) i) : Scoped Γ.up (k+i) (a,j) := by
  rintro _ (⟨f,rfl⟩|he)
  · exact (h _ f.property).trans_le (cap_mono _ (by omega))
  · rw [Set.mem_singleton_iff.mp he]
    exact hj.trans_le (cap_mono _ (by omega))

theorem Term.cap (h : Term Γ f) (k : ℕ) :
    ∃ i, ∀ a, Scoped Γ k a → f a < capacity (Γ.input a) i := by
  induction h with
  | var h => exact ⟨k,fun a ha => ha _ h⟩
  | const n =>
    refine ⟨n,fun a _ => Nat.lt_two_pow_self.trans_le ?_⟩
    unfold capacity
    apply Nat.pow_le_pow_left
    rw [pow_succ]
    have : 0 < 2^(Γ.input a).length.size := by positivity
    omega
  | add _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := ik
    refine ⟨i+j+1,fun a ha => ?_⟩
    have h₁ := (hi a ha).trans_le (cap_mono _ (show i ≤ i+j by omega))
    have h₂ := (hj a ha).trans_le (cap_mono _ (show j ≤ i+j by omega))
    have hs : 2 ≤ 2^((Γ.input a).length.size+1) := by
      rw [pow_succ]
      have : 0 < 2^(Γ.input a).length.size := by positivity
      omega
    have := Nat.mul_le_mul_left (capacity (Γ.input a) (i+j)) hs
    rw [show capacity (Γ.input a) (i+j+1) =
      capacity (Γ.input a) (i+j) * 2^((Γ.input a).length.size+1) from pow_succ _ _]
    dsimp only
    omega
  | mul _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := ik
    refine ⟨i+j,fun a ha => ?_⟩
    rw [capacity,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (hi a ha) (hj a ha)

theorem Bare.tuples (h : Bare O Γ P) (k : ℕ) :
    ∃ Q, Tuples O Γ Q ∧ ∀ a, Scoped Γ k a → (Q a ↔ P a) := by
  classical
  induction h generalizing k with
  | eq h g => exact ⟨_,.eq h g,fun _ _ => Iff.rfl⟩
  | lt h g => exact ⟨_,.lt h g,fun _ _ => Iff.rfl⟩
  | bit h g => exact ⟨_,.bit h g,fun _ _ => Iff.rfl⟩
  | read h => exact ⟨_,.read h,fun _ _ => Iff.rfl⟩
  | not _ ih =>
    obtain ⟨_,h,he⟩ := ih k
    exact ⟨_,h.not,fun a ha => not_congr (he a ha)⟩
  | and _ _ ih ik =>
    obtain ⟨_,h,he⟩ := ih k
    obtain ⟨_,g,hi⟩ := ik k
    exact ⟨_,h.and g,fun a ha => and_congr (he a ha) (hi a ha)⟩
  | @ex A Γ f p h hw _ ih =>
    obtain ⟨i,hi⟩ := h.cap k
    obtain ⟨q,hq,he⟩ := ih (k+i)
    refine ⟨_,Tuples.ex (p := fun a j => q (a,j)) i hq,fun a ha => ?_⟩
    constructor
    · rintro ⟨j,hj,hj'⟩
      exact ⟨j,(he _ (ha.extend hj)).mp hj'⟩
    · intro hp
      obtain ⟨j,hj,hj'⟩ := hw a hp
      have ht := hj.trans_lt (hi a ha)
      exact ⟨j,ht,(he _ (ha.extend ht)).mpr hj'⟩
  | @oracle A Γ w h _ ih =>
    obtain ⟨i,hi⟩ := h.term.cap k
    obtain ⟨q,hq,he⟩ := ih (k+i)
    let v (a : A) : Word := List.ofFn (fun j : Fin (w a).length => decide (q (a,j.val)))
    have hl : Name Γ (fun a => (v a).length) := by simpa [v] using h
    have hb : Tuples O Γ.up (fun a => bitAt (v a.1) a.2 = true) := by
      apply ((Tuples.lt .snd h.fst).and hq).congr
      rintro ⟨a,j⟩
      by_cases hj : j < (w a).length <;> simp [v,bitAt,hj]
    refine ⟨_,Tuples.oracle (w := v) hl hb,fun a ha => ?_⟩
    have hv : v a = w a := by
      apply List.ext_getElem
      · simp [v]
      intro j _ hj
      simp only [v,List.getElem_ofFn]
      have hj' := he (a,j) (ha.extend (hj.trans (hi a ha)))
      exact Bool.eq_iff_iff.mpr (by simpa [bitAt,hj] using hj')
    rw [hv]

end PlanarHgas.Circuits.FO
