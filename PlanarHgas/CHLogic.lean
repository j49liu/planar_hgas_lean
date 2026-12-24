import PlanarHgas.CHDecoder
import PlanarHgas.FODlog

/-! A single fixed formula for the succinct-input decoder. Counts
range over addresses of polynomial length in the gate count. -/

namespace PlanarHgas.CHR

open BitWords FixedField Finset Circuits.FO
open scoped Classical

variable {A : Type} {Γ : Context A} {N p g i e j z : A → ℕ}

private theorem someLt {P : A → ℕ → Prop} (hp : Value majority Γ p)
    (h : Bare majority Γ.up (fun a => P a.1 a.2)) :
    Bare majority Γ (fun a => ∃ i < p a, P a i) := by
  apply (hp.ex (P := fun a i => i < p a ∧ P a i) ((Value.snd.lt hp.fst).and h)).congr
  exact fun _ => ⟨fun ⟨i,_,hi,he⟩ => ⟨i,hi,he⟩,fun ⟨i,hi,he⟩ => ⟨i,hi.le,hi,he⟩⟩

private theorem allLt {P : A → ℕ → Prop} (hp : Value majority Γ p)
    (h : Bare majority Γ.up (fun a => P a.1 a.2)) :
    Bare majority Γ (fun a => ∀ i < p a, P a i) :=
  (someLt (P := fun a i => ¬P a i) hp h.not).not.congr (by simp)

private theorem prime_def (hp : Value majority Γ p) :
    Bare majority Γ (fun a => (p a).Prime) := by
  simp only [Nat.prime_def_lt,Nat.dvd_iff_mod_eq_zero]
  apply ((Value.const 2).le hp).and
  apply allLt hp
  exact ((hp.fst.mod .snd).eq (.const 0)).imp (Value.snd.eq (.const 1))

private theorem fourth (hi : Value majority Γ i) :
    Value majority Γ (fun a => i a ^ 4) :=
  ((hi.mul hi).mul (hi.mul hi)).congr (fun _ => by ring)

private theorem lookup_def (hn : Value majority Γ N) (hg : Value majority Γ g)
    (he : Value majority Γ e) (hp : Value majority Γ p) :
    Value majority Γ (fun a => lookup (Γ.input a) (N a) (g a) (e a) (p a)) := by
  have hb := fourth (hn.add (.const 2))
  have ha := hb.mul (hp.add (hb.mul (he.add (hb.mul hg))))
  unfold lookup
  apply Value.sum hn (.const 1)
  · exact Value.ite (Value.snd.add ha.fst).read (.const 1) (.const 0)
  · intro a r _
    split <;> omega

theorem cycle_def (hn : Value majority Γ N) (hp : Value majority Γ p)
    (hg : Value majority Γ g) :
    Bare majority Γ (fun a => tableCycle (Γ.input a) (N a) (p a) (g a)) := by
  unfold tableCycle
  have hb := hp.sub (.const 1)
  apply allLt hp
  apply ((Value.const 0).lt .snd).imp
  apply someLt hb.fst
  apply ((lookup_def hn.fst.fst hg.fst.fst (Value.snd.add (.const 1)) hp.fst.fst).eq
    Value.snd.fst).and
  apply allLt hb.fst.fst
  exact ((lookup_def hn.fst.fst.fst hg.fst.fst.fst (Value.snd.add (.const 1))
    hp.fst.fst.fst).eq Value.snd.fst.fst).imp (Value.snd.eq Value.snd.fst)

theorem hits_def (hn : Value majority Γ N) (hp : Value majority Γ p)
    (hg : Value majority Γ g) (hi : Value majority Γ i) :
    Value majority Γ (fun a => tableHits (Γ.input a) (N a) (p a) (g a) (i a)) := by
  have hl := lookup_def hn hg (hi.add (.const 1)) hp
  unfold tableHits
  apply Value.sum (hn.add (.const 1)) (.const 1)
  · exact Value.ite ((prime_def .snd).and ((Value.snd.eq hp.fst).not.and
      (hl.fst.eq (Value.snd.mod hp.fst)))) (.const 1) (.const 0)
  · intro a q _
    split <;> omega

private theorem tableHits_le (w : Word) (N p g i : ℕ) : tableHits w N p g i ≤ N+1 := by
  unfold tableHits
  rw [sum_boole,Nat.cast_id]
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem mass_def (hn : Value majority Γ N) (hp : Value majority Γ p)
    (hg : Value majority Γ g) :
    Value majority Γ (fun a => tableMass (Γ.input a) (N a) (p a) (g a)) := by
  unfold tableMass
  apply Value.sum (hp.sub (.const 1)) (hp.mul (hn.add (.const 1)))
  · exact Value.snd.mul (hits_def hn.fst hp.fst hg.fst .snd)
  · intro a i hi
    exact Nat.mul_le_mul (by omega) (tableHits_le _ _ _ _ _)

theorem enabled_def (hn : Value majority Γ N) (hj : Value majority Γ j)
    (hp : Value majority Γ p) (hz : Value majority Γ z) :
    Bare majority Γ (fun a => enabled (Γ.input a) (N a) (j a) (p a) (z a)) := by
  have hw := lookup_def hn (.const 0) (.const 0) hp
  have h₂ := lookup_def hn (.const 2) (hj.add (.const 1)) hp
  have hs := (hw.mul h₂).mod hp
  have hm := mass_def hn.fst hp.fst .snd
  have hc := lookup_def hn.fst .snd (hm.add (.const 1)) hp.fst
  unfold enabled
  apply (prime_def hp).and
  apply someLt hp
  apply (cycle_def hn.fst hp.fst .snd).and
  apply someLt hp.fst
  exact (((hc.fst.mul .snd).mod hp.fst.fst).eq hs.fst.fst).and
    (hz.fst.fst.lt ((((Value.const 32).mul hn.fst.fst).mul .snd).div hp.fst.fst))

theorem row_def (hn : Value majority Γ N) (hj : Value majority Γ j)
    (hp : Value majority Γ p) :
    Value majority Γ (fun a => row (Γ.input a) (N a) (j a) (p a)) := by
  unfold row
  apply Value.sum ((Value.const 32).mul hn) (.const 1)
  · exact Value.ite (enabled_def hn.fst hj.fst hp.fst .snd) (.const 1) (.const 0)
  · intro a z _
    split <;> omega

theorem value_def (hn : Value majority Γ N) (hj : Value majority Γ j) :
    Value majority Γ (fun a => value (Γ.input a) (N a) (j a)) := by
  unfold value
  apply Value.mod _ ((Value.const 32).mul hn)
  apply Value.sum (hn.add (.const 1)) ((Value.const 32).mul hn)
  · exact row_def hn.fst hj.fst .snd
  · intro a p _
    unfold row
    rw [sum_boole,Nat.cast_id]
    exact (card_filter_le _ _).trans_eq (card_range _)

private theorem off_def (hn : Value majority Γ N) (hj : Value majority Γ j) :
    Bare majority Γ (fun a => off (Γ.input a) (N a) (j a)) :=
  (((Value.const 2).mul hn).le (value_def hn hj)).and
    ((value_def hn hj).le ((Value.const 30).mul hn))

theorem decoder_def (hn : Value majority Γ N) :
    Bare majority Γ (fun a => decode (Γ.input a) (N a)) := by
  unfold decode
  apply ((Value.const 2).mul hn).ex
  apply (off_def hn.fst .snd).and
  apply ((value_def hn.fst .snd).lt ((Value.const 16).mul hn.fst)).and
  apply allLt .snd
  exact (off_def hn.fst.fst .snd).not

theorem decoder_uniform : Decides majority accepts := by
  apply decides_iff.mpr
  apply root_tuples_iff.mpr
  unfold BITUniform accepts
  apply length_value.ex
  exact ((fourth (fourth (Value.snd.add (.const 2)))).eq length_value.fst).and
    (decoder_def .snd)

theorem decoder_direct : Serial.Direct majority accepts := Serial.direct_of_schema decoder_uniform

end PlanarHgas.CHR
