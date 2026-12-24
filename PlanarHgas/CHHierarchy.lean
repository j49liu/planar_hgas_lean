import PlanarHgas.FPUnary
import PlanarHgas.FPIndex
import PlanarHgas.FOIndex

/-! A typed counting hierarchy. Leaves are deterministic BitModel
programs of polynomial cost. A majority step uses a polynomially
bounded number k of independent binary choices, accepting strictly more
than half of their 2^k outcomes. Each construction is a fixed finite
tree, so both nesting and Boolean combinations have constant depth. -/

namespace PlanarHgas.BitModel

open BitWords FixedField Finset Polynomial
open scoped Classical

noncomputable def votes (n : ℕ) (p : ℕ → Prop) : ℕ :=
  ∑ i ∈ range n, if p i then 1 else 0

inductive CH : {X : Type} → [Width X] → (X → Prop) → Prop
  | leaf {X : Type} [Width X] {f : X → Bool} :
      FP f → CH (fun x => f x = true)
  | not {X : Type} [Width X] {p} :
      CH p → CH (fun x : X => ¬ p x)
  | and {X : Type} [Width X] {p q} :
      CH p → CH q → CH (fun x : X => p x ∧ q x)
  | majority {X : Type} [Width X] {k : X → ℕ} {p : X → ℕ → Prop} :
      Small k → CH (fun a : X × ℕ => p a.1 a.2) →
      CH (fun x => 2^(k x) < 2 * votes (2^(k x)) (p x))

variable {A B : Type} [Width A] [Width B] {P Q : A → Prop} {f g : A → ℕ}

theorem CH.congr (h : CH P) (he : ∀ x, P x ↔ Q x) : CH Q :=
  (show P = Q from funext fun a => propext (he a)) ▸ h

theorem CH.or (hp : CH P) (hq : CH Q) : CH (fun a => P a ∨ Q a) :=
  (hp.not.and hq.not).not.congr (fun _ => by tauto)

theorem CH.lt (hf : FP f) (hg : FP g) : CH (fun a => f a < g a) :=
  (CH.leaf (hf.nlt hg)).congr (by simp)

theorem CH.eq (hf : FP f) (hg : FP g) : CH (fun a => f a = g a) :=
  (CH.leaf (hf.neq hg)).congr (by simp)

theorem CH.preimage {v : B → A} (h : CH P) (hv : FP v) : CH (fun b => P (v b)) := by
  induction h generalizing B with
  | leaf h => exact .leaf (h.comp hv)
  | not _ ih => exact (ih hv).not
  | and _ _ ih ik => exact (ih hv).and (ik hv)
  | @majority X _ k p hk _ ih =>
    have hb : Small (fun b => k (v b)) := by
      obtain ⟨q,hq⟩ := hk.bound
      obtain ⟨r,hr⟩ := hv.output
      refine ⟨hk.fp.comp hv,q.comp r,fun b => ?_⟩
      rw [eval_comp]
      exact (hq _).trans (poly_mono _ (hr b))
    exact CH.majority (p := fun b => p (v b)) hb
      (ih ((hv.comp FP.id.fst).pair FP.id.snd))

theorem Reduces.inCH {P Q : Word → Prop} (h : Reduces P Q) (hq : CH Q) : CH P := by
  obtain ⟨f,hf,he⟩ := h
  exact (hq.preimage hf).congr (fun w => (he w).symm)

theorem votes_le (n : ℕ) (p : ℕ → Prop) : votes n p ≤ n := by
  unfold votes
  rw [sum_boole,Nat.cast_id]
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem votes_cut (n t : ℕ) : votes n (fun i => i < t) = min n t := by
  unfold votes
  have hc : (range n).filter (fun i => i < t) = range (min n t) := by
    ext i
    simp
  have he : (∑ i ∈ range n, if i < t then 1 else (0 : ℕ)) = min n t := by
    rw [sum_boole,Nat.cast_id,hc,card_range]
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  congr 1

theorem pad_count {n H : ℕ} (hn : n ≤ H) (t : ℕ) (p : ℕ → Prop) :
    votes (2*H) (fun i => (i < n ∧ p i) ∨ (¬i < H ∧ i-H < H+1-t)) =
      votes n p + min H (H+1-t) := by
  let q i := (i < n ∧ p i) ∨ (¬i < H ∧ i-H < H+1-t)
  change votes (2*H) q = _
  have h₀ : votes H q = votes n p := by
    conv_lhs => rw [show H = n+(H-n) by omega]
    rw [votes,sum_range_add]
    conv_rhs => rw [← add_zero (votes n p)]
    apply congrArg₂ (· + ·) _ (by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact if_neg (by unfold q; omega))
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    by_cases hp : p i <;> simp [q,this,this.trans_le hn,hp]
  rw [two_mul,votes,sum_range_add,← votes, h₀,← votes_cut]
  congr 1
  apply sum_congr rfl
  intro i _
  have h : ¬H+i < n := by omega
  by_cases ht : i < H+1-t <;> simp [q,h,ht]

theorem CH.threshold [HasFuel A] {n t : A → ℕ} {p : A → ℕ → Prop}
    (hn : FP n) (ht : FP t) (hp : CH (fun a : A × ℕ => p a.1 a.2)) :
    CH (fun x => t x ≤ votes (n x) (p x)) := by
  let H (a : A) := 2^(n a).size
  have hh : FP H := hn.size.powTwo
  have hl : CH (fun a : A × ℕ => a.2 < n a.1 ∧ p a.1 a.2) :=
    (CH.lt FP.id.snd (hn.comp FP.id.fst)).and hp
  have hr : CH (fun a : A × ℕ => ¬a.2 < H a.1 ∧ a.2-H a.1 < H a.1+1-t a.1) :=
    (CH.lt FP.id.snd (hh.comp FP.id.fst)).not.and
      (CH.lt (FP.id.snd.nsub (hh.comp FP.id.fst))
        (((hh.nadd (.const 1)).nsub ht).comp FP.id.fst))
  have hv := CH.majority (p := fun a i =>
    (i < n a ∧ p a i) ∨ (¬i < H a ∧ i-H a < H a+1-t a))
    (hn.size.add (.const 1)) (hl.or hr)
  apply ((CH.eq ht (.const 0)).or hv).congr
  intro a
  have hb : n a ≤ H a := (Nat.size_le.mp (le_refl _)).le
  dsimp only
  rw [pow_succ',pad_count hb]
  have := votes_le (n a) (p a)
  unfold H at *
  omega

theorem CH.exists_le [HasFuel A] {n : A → ℕ} {p : A → ℕ → Prop}
    (hn : FP n) (hp : CH (fun a : A × ℕ => p a.1 a.2)) :
    CH (fun x => ∃ i ≤ n x, p x i) := by
  apply (CH.threshold (p := p) (hn.nadd (.const 1)) (.const 1) hp).congr
  intro x
  rw [votes,sum_boole,Nat.cast_id]
  simp [Finset.Nonempty]

private theorem votes_word (w : Word) :
    votes w.length (fun i => bitAt w i = true) = w.count true := by
  induction w with
  | nil => simp [votes]
  | cons b w ih =>
    rw [List.length_cons,votes,sum_range_succ',List.count_cons,← ih,votes]
    cases b <;> simp [bitAt] <;> apply sum_congr rfl <;> intro i _ <;> congr 1

theorem CH.word_majority [HasFuel A] {w : A → Word}
    (hn : FP (fun a => (w a).length))
    (hp : CH (fun a : A × ℕ => bitAt (w a.1) a.2 = true)) :
    CH (fun x => FixedField.majority (w x)) := by
  have h := CH.threshold (p := fun a i => bitAt (w a) i = true)
    hn ((hn.nadd (.const 1)).ndiv (.const 2)) hp
  apply ((CH.lt (.const 0) hn).and h).congr
  intro a
  rw [votes_word,FixedField.majority]
  omega

end PlanarHgas.BitModel
