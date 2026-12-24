import PlanarHgas.FOArithmetic

/-! A majority gate counts a definable set by adding a prefix of
constant bits. The case of an empty list needs its own threshold test.
Replication then gives the sum of polynomially bounded integers. -/

namespace PlanarHgas.Circuits.FO

open BitWords FixedField Finset
open scoped Classical

variable {A : Type} {Γ : Context A} {n t : A → ℕ} {P : A → ℕ → Prop}

private noncomputable def tally (k : ℕ) (p : ℕ → Prop) :=
  ∑ i ∈ range k, if p i then 1 else (0 : ℕ)

private theorem tally_eq (k : ℕ) (p : ℕ → Prop) [h : DecidablePred p] :
    tally k p = ∑ i ∈ range k, if p i then 1 else (0 : ℕ) := by
  apply sum_congr rfl
  intro i _
  congr 1

private theorem tally_le (k : ℕ) (p : ℕ → Prop) : tally k p ≤ k := by
  unfold tally
  rw [sum_boole,Nat.cast_id]
  exact (card_filter_le _ _).trans_eq (card_range _)

private theorem tally_lt {k m : ℕ} (h : m ≤ k) : tally k (fun i => i < m) = m := by
  rw [tally_eq k (fun i => i < m),sum_boole,Nat.cast_id]
  have he : (range k).filter (fun i => i < m) = range m := by
    ext
    simp
    omega
  rw [he,card_range]

private theorem count_true (k : ℕ) (p : ℕ → Prop) :
    (List.ofFn (fun i : Fin k => decide (p i.val))).count true = tally k p := by
  induction k generalizing p with
  | zero => simp [tally]
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons]
    simp only [Fin.val_succ]
    rw [tally,sum_range_succ']
    congr 1
    · exact ih (fun i => p (i+1))
    · simp

private noncomputable def vector (n : ℕ) (p : ℕ → Prop) :=
  List.ofFn (fun i : Fin n => decide (p i.val))

private noncomputable def padded (k l : ℕ) (p : ℕ → Prop) :=
  vector (k+k) (fun i => if i < k then p i else i-k < k-l)

private theorem padded_iff (k l : ℕ) (p : ℕ → Prop) :
    (l = 0 ∨ l ≤ k ∧ majority (padded k l p)) ↔ l ≤ tally k p := by
  have hc : (padded k l p).count true = tally k p + (k-l) := by
    have hh := count_true (k+k) (fun i => if i < k then p i else i-k < k-l)
    unfold padded vector
    rw [hh,tally,sum_range_add]
    congr 1
    · exact sum_congr rfl (fun i hi => by rw [if_pos (mem_range.mp hi)])
    · conv_rhs => rw [← tally_lt (Nat.sub_le k l)]
      unfold tally
      exact sum_congr rfl (fun i hi => by simp)
  have hl : (padded k l p).length = k+k := List.length_ofFn
  rw [majority,hc,hl]
  have := tally_le k p
  omega

private theorem threshold (hn : Value majority Γ n) (ht : Value majority Γ t)
    (hp : Bare majority Γ.up (fun a => P a.1 a.2)) :
    Bare majority Γ (fun a => t a ≤ tally (n a) (P a)) := by
  let v (a : A) := padded (n a) (t a) (P a)
  have hl : Value majority Γ (fun a => (v a).length) :=
    (hn.add hn).congr (fun _ => List.length_ofFn.symm)
  have hb : Bare majority Γ.up (fun a => bitAt (v a.1) a.2 = true) := by
    apply ((Value.snd.lt hl.fst).and ((Value.snd.lt hn.fst).ite hp
      ((Value.snd.sub hn.fst).lt (hn.fst.sub ht.fst)))).congr
    rintro ⟨a,i⟩
    by_cases h : i < n a + n a <;> simp [v,padded,vector,bitAt,h]
  obtain ⟨_,he,hbnd⟩ := hl.bound
  have hw := (Form.oracle_length (f := v) he hbnd hl.graph.form hb.form).bare
  exact ((ht.eq (.const 0)).or ((ht.le hn).and hw)).congr (fun _ => padded_iff _ _ _)

private theorem count_def (hn : Value majority Γ n)
    (hp : Bare majority Γ.up (fun a => P a.1 a.2)) :
    Value majority Γ (fun a => tally (n a) (P a)) := by
  have ⟨_,hb,he⟩ := hn.bound
  refine ⟨⟨_,hb,fun a => (tally_le _ _).trans (he a)⟩,?_⟩
  have hh {t' : A × ℕ → ℕ} (ht : Value majority Γ.up t') : Bare majority Γ.up
      (fun a => t' a ≤ tally (n a.1) (P a.1)) :=
    threshold (P := fun a => P a.1) hn.fst ht hp.slide
  apply ((hh .snd).and (hh (Value.snd.add (.const 1))).not).congr
  intro a
  omega

theorem Value.sum {b : A → ℕ} {f : A → ℕ → ℕ} (hn : Value majority Γ n)
    (hb : Value majority Γ b) (hf : Value majority Γ.up (fun a => f a.1 a.2))
    (he : ∀ a i, i < n a → f a i ≤ b a) :
    Value majority Γ (fun a => ∑ i ∈ range (n a), f a i) := by
  let p (a : A) (i : ℕ) := i % b a < f a (i / b a)
  have hp : Bare majority Γ.up (fun a => p a.1 a.2) :=
    (Value.snd.mod hb.fst).lt (hf.slide.atArg (Value.snd.div hb.fst))
  apply (count_def (P := p) (hn.mul hb) hp).congr
  intro a
  rw [tally_eq (n a*b a) (fun i => i % b a < f a (i / b a))]
  rw [sum_flat (n a) (b a) (fun i j => if j < f a i then 1 else (0 : ℕ))]
  exact sum_congr rfl (fun i hi => (tally_eq _ (fun j => j < f a i)).symm.trans
    (tally_lt (he a i (mem_range.mp hi))))

end PlanarHgas.Circuits.FO
