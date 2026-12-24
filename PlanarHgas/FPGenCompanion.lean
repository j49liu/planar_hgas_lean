import PlanarHgas.FPGenShape

/-! The companion matrix and multiplication by negative i. -/
namespace PlanarHgas.BitModel.Builder
open Slp

def companion (o : Shape) (n : ℕ) (τ : Clock) (d : List ℤ) : Gen Mat :=
  tab o.2 fun ij =>
    if ij.2.1 = ij.1.1 then
      if ij.2.2+1 = n then do
        let t ← integer τ (-(read d ij.1.2))
        let l ← integer τ (read d n)
        emit .div t l
      else if ij.2.2+1 = ij.1.2 then pure 0 else nilWire
    else nilWire

def negEntry (ij : Slot) : Gen ℕ :=
  if ij.2.1 = 0 then
    if (1,ij.2.2) = ij.1 then do
      let v ← nilWire
      emit .sub v 0
    else nilWire
  else if (0,ij.2.2) = ij.1 then pure 0 else nilWire

def negI (o : Shape) : Gen Mat := tab o.2 negEntry

def seed (o : Shape) (r : Mat) : Gen Mat := do
  let j ← negI o
  product o j r

abbrev CompanionData := Shape × ℕ × Clock × List ℤ

theorem companion_build : Build (fun t : CompanionData => companion t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold companion
  apply tab_build Safe.id.fst.snd
  apply Build.ifp
  · exact FP.id.snd.snd.fst.neq FP.id.snd.fst.fst
  · apply Build.ifp
    · exact (FP.id.snd.snd.snd.nadd (.const 1)).neq FP.id.fst.snd.fst
    · apply Build.seq
      · apply int_build
        · safe_gen
        apply Safe.neg
        apply Safe.read <;> safe_gen
      apply Build.seq
      · apply int_build
        · safe_gen
        apply Safe.read <;> safe_gen
      exact emit_build _ Safe.id.fst.snd Safe.id.snd
    apply Build.ifp
    · exact (FP.id.snd.snd.snd.nadd (.const 1)).neq FP.id.snd.fst.snd
    · exact Safe.zero.pure
    exact nil_build
  exact nil_build

theorem negEntry_build : Build negEntry := by
  change Build (fun ij => negEntry ij)
  unfold negEntry
  apply Build.ifp
  · exact FP.id.snd.fst.neq (.const 0)
  · apply Build.ifp
    · exact EqFP.eq.comp (((FP.const 1).pair FP.id.snd.snd).pair FP.id.fst)
    · apply Build.seq nil_build
      exact emit_build _ Safe.id.snd .zero
    exact nil_build
  apply Build.ifp
  · exact EqFP.eq.comp (((FP.const 0).pair FP.id.snd.snd).pair FP.id.fst)
  · exact Safe.zero.pure
  exact nil_build

theorem seed_build : Build (fun t : Shape × Mat => seed t.1 t.2) := by
  unfold seed negI
  apply Build.seq
  · apply tab_build Safe.id.fst.snd
    exact negEntry_build.comp Safe.id.snd
  have h := product_build.comp (show Safe (fun t : (Shape × Mat) × Mat =>
    (t.1.1,t.2,t.1.2)) by safe_gen)
  dsimp only at h ⊢
  exact h

theorem send_companion (n : ℕ) (τ : Clock) (d : List ℤ) :
    Sends (Emit.companion n τ.length (read d)) (companion (shape n) n τ d) (Agrees slot) := by
  unfold Emit.companion companion
  apply send_table slot_inj
  intro ij
  simp only [slot,key,Fin.val_inj]
  split
  · split
    · apply (send_integer τ _).bind
      rintro i _ rfl
      apply (send_integer τ _).bind
      rintro j _ rfl
      exact send_emit _ _ _
    split
    · exact Sends.pure rfl
    exact send_zero
  exact send_zero

theorem send_negEntry {n : ℕ} (ij : Emit.Index n × Emit.Index n) :
    Sends (Emit.integer 0 (Emit.negISlot ij.1 ij.2)) (negEntry (slot ij)) Eq := by
  have h₁ : (1,(key ij.2).2) = key ij.1 ↔ ((1:Fin 2),ij.2.2) = ij.1 :=
    (show key (1,ij.2.2) = key ij.1 ↔ _ from key_inj.eq_iff)
  have h₀ : (0,(key ij.2).2) = key ij.1 ↔ ((0:Fin 2),ij.2.2) = ij.1 :=
    (show key (0,ij.2.2) = key ij.1 ↔ _ from key_inj.eq_iff)
  have he : (key ij.2).1 = 0 ↔ ij.2.1 = 0 :=
    (show ij.2.1.val = (0:Fin 2).val ↔ _ from Fin.val_inj)
  simp only [Emit.negISlot,negEntry,slot,h₁,h₀,he]
  split
  · split
    · simp only [Emit.integer,show (-1:ℤ) ≠ 1 by decide,neg_ne_zero.mpr one_ne_zero,if_false]
      apply send_zero.bind
      rintro i _ rfl
      exact send_emit _ _ _
    exact send_zero
  split
  · exact Sends.pure rfl
  exact send_zero

theorem send_seed {n : ℕ} {R : Emit.Wires (Emit.Index n)} {r : Mat} (hr : Agrees slot R r) :
    Sends (Emit.seed n R) (seed (shape n) r) (Agrees slot) := by
  unfold Emit.seed seed Emit.negI negI
  apply (send_table slot_inj (send_negEntry (n := n))).bind
  intro J j hj
  exact send_product hj hr

end PlanarHgas.BitModel.Builder
