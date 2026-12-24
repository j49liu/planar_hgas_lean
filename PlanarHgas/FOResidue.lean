import PlanarHgas.FOProductTape

/-! Modular products in the BIT grammar. The size hypotheses on m
pay for the inner and outer register sequences. -/

namespace PlanarHgas.Circuits.FO

open Tape

variable {A : Type} {Γ : Context A} {O : Language}
  {x y m i r q t : A → ℕ}

def Small (Γ : Context A) (m : A → ℕ) := ∃ b, Term Γ b ∧ ∀ a, 2^(64*(m a+1)) ≤ b a

theorem Small.fst (h : Small Γ m) : Small Γ.up (fun a => m a.1) := by
  obtain ⟨_,hb,he⟩ := h
  exact ⟨_,hb.fst,fun a => he a.1⟩

private theorem reduce_def (hx : Value O Γ x) (hr : Value O Γ r) (hm : Value O Γ m) :
    Bare O Γ (fun a => reduce (x a) (r a) (m a)) :=
  (hr.lt hm).and ((hx.eq hr).or ((hx.eq (hr.add hm)).or (hx.eq ((hr.add hm).add hm))))

private theorem step_def (hx : Value O Γ x) (hy : Value O Γ y) (hm : Value O Γ m)
    (hi : Value O Γ i) (hr : Value O Γ r) (hq : Value O Γ q) :
    Bare O Γ (fun a => step (x a) (y a) (m a) (i a) (r a) (q a)) :=
  ((hx.bit hi).imp (reduce_def ((hq.add hq).add hy) hr hm)).and
    ((hx.bit hi).not.imp (reduce_def (hq.add hq) hr hm))

private theorem segment_def (hx : Value O Γ x) (hy : Value O Γ y) (hm : Value O Γ m)
    (hi : Value O Γ i) (hr : Value O Γ r) (hq : Value O Γ q) (ht : Value O Γ t) :
    Bare O Γ (fun a => segment (x a) (y a) (m a) (i a) (r a) (q a) (t a)) := by
  let hw := hm.width
  unfold Tape.segment
  apply Bare.and ((ht.cell (.const 0) hw).eq hr)
  apply Bare.and ((ht.cell (hw.offset hm) hw).eq hq)
  apply hw.all
  apply Bare.imp (Value.snd.lt hw.fst)
  have hj := Value.snd.offset hm.fst
  exact step_def hx.fst hy.fst hm.fst (hi.fst.add .snd)
    (ht.fst.cell hj hw.fst) (ht.fst.cell (hj.add hw.fst) hw.fst)

private theorem block_def (hx : Value O Γ x) (hy : Value O Γ y) (hm : Value O Γ m)
    (hi : Value O Γ i) (hr : Value O Γ r) (hq : Value O Γ q) (hs : Small Γ m) :
    Bare O Γ (fun a => block (x a) (y a) (m a) (i a) (r a) (q a)) := by
  obtain ⟨_,hb,he⟩ := hs
  unfold block
  apply Bare.ex hb _ (segment_def hx.fst hy.fst hm.fst hi.fst hr.fst hq.fst .snd)
  intro a h
  obtain ⟨t,ht,h'⟩ := block_short h
  exact ⟨t,ht.trans (he a),h'⟩

private theorem sequence_def (hx : Value O Γ x) (hy : Value O Γ y) (hm : Value O Γ m)
    (hr : Value O Γ r) (ht : Value O Γ t) (hs : Small Γ m) :
    Bare O Γ (fun a => sequence (x a) (y a) (m a) (r a) (t a)) := by
  let hw := hm.width
  unfold Tape.sequence
  apply Bare.and ((ht.cell (.const 0) hw).eq hr)
  apply hx.size.all
  have hj := Value.snd.offset hm.fst
  have hj' := ht.fst.cell hj hw.fst
  exact ((hx.size.fst.le hj).imp (hj'.eq (.const 0))).and
    ((hj.lt hx.size.fst).imp (block_def hx.fst hy.fst hm.fst hj hj'
      (ht.fst.cell (hj.add hw.fst) hw.fst) hs.fst))

private theorem residue_def (hx : Value O Γ x) (hy : Value O Γ y) (hm : Value O Γ m)
    (hr : Value O Γ r) (hs : Small Γ m) :
    Bare O Γ (fun a => y a < m a ∧ r a = (x a * y a) % m a) := by
  obtain ⟨_,hb,he⟩ := hx.bound
  have ⟨_,hc,hf⟩ := hs
  have ht (a : A) (h : y a < m a) :
      ∃ t ≤ 2^((x a).size + 64*(m a+1)), sequence (x a) (y a) (m a) ((x a*y a)%m a) t :=
    sequence_complete _ h
  apply (Bare.ex (p := fun a t => y a < m a ∧ sequence (x a) (y a) (m a) (r a) t)
    (((hb.add hb).add (.const 1)).mul hc) ?_
    ((hy.lt hm).fst.and (sequence_def hx.fst hy.fst hm.fst hr.fst .snd hs.fst))).congr
  · intro a
    constructor
    · exact fun ⟨_,h,h'⟩ => ⟨h,sequence_sound h h'⟩
    · rintro ⟨h,hr⟩
      obtain ⟨t,_,ht⟩ := ht a h
      exact ⟨t,h,hr.symm ▸ ht⟩
  · rintro a ⟨t,h,h'⟩
    have hh := sequence_sound h h'
    obtain ⟨u,hu,hu'⟩ := ht a h
    refine ⟨u,hu.trans ?_,h,hh.symm ▸ hu'⟩
    rw [pow_add]
    exact Nat.mul_le_mul ((pow_size_bound _).trans (Nat.add_le_add_right
      (Nat.add_le_add (he a) (he a)) _)) (hf a)

theorem product_mod_def (hx : Value O Γ x) (hy : Value O Γ y) (hm : Value O Γ m)
    (hz : Value O Γ r) (hs : Small Γ m) :
    Bare O Γ (fun a => 1 < m a → r a % m a = (x a * y a) % m a) := by
  have h : Bare O Γ (fun a => ∃ s ≤ m a, ∃ t ≤ m a,
      (1 < m a ∧ s = (y a * 1) % m a) ∧ (1 < m a ∧ t = (r a * 1) % m a) ∧
      (s < m a ∧ t = (x a * s) % m a)) := by
    apply hm.ex
    apply hm.fst.ex
    exact (residue_def hy.fst.fst (.const 1) hm.fst.fst Value.snd.fst hs.fst.fst).and
      ((residue_def hz.fst.fst (.const 1) hm.fst.fst .snd hs.fst.fst).and
        (residue_def hx.fst.fst Value.snd.fst hm.fst.fst .snd hs.fst.fst))
  apply (((Value.const 1).lt hm).imp h).congr
  intro a
  simp only [mul_one]
  constructor
  · intro he hp
    obtain ⟨s,_,t,_,⟨_,rfl⟩,⟨_,rfl⟩,_,ht⟩ := he hp
    rwa [Nat.mul_mod_mod] at ht
  · intro he hp
    have h₁ := Nat.mod_lt (y a) (show 0 < m a by omega)
    have h₂ := Nat.mod_lt (r a) (show 0 < m a by omega)
    exact ⟨_,h₁.le,_,h₂.le,⟨hp,rfl⟩,⟨hp,rfl⟩,h₁,by rw [Nat.mul_mod_mod,he hp]⟩

end PlanarHgas.Circuits.FO
