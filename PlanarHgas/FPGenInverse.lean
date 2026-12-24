import PlanarHgas.FPGenSolve

/-! All columns of the inverse and the identity matrix. -/
namespace PlanarHgas.BitModel.Builder
open Slp
open private columns from PlanarHgas.EmitInverse

def fill {B : Type} (bs : List B) (f : B → ℕ) := bs.map (fun b => (b,f b))

theorem get_fill {B : Type} [DecidableEq B] {b : B} {bs : List B} (h : b ∈ bs) (f : B → ℕ) :
    get b (fill bs f) = f b := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    rw [fill,List.map_cons,get]
    split
    · subst a; rfl
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ‹_›))

variable {A B : Type} [Width A] [Width B] [Frame A] [Frame B]

theorem fill_safe {bs : A → List B} {f : A → B → ℕ} (hb : Safe bs)
    (hf : Safe (fun t : A × B => f t.1 t.2)) :
    Safe (fun x => fill (bs x) (f x)) :=
  hb.mapWith (f := fun x b => (b,f x b)) (Safe.id.snd.pair hf)

theorem Safe.choose [DecidableEq B] [EqFP B] {f g : A → B} {a b : A → ℕ}
    (hf : Safe f) (hg : Safe g) (ha : Safe a) (hb : Safe b) :
    Safe (fun t => if f t = g t then a t else b t) := by
  refine ⟨((EqFP.eq.comp (hf.fp.pair hg.fp)).cond ha.fp hb.fp).congr (by simp),?_⟩
  intro l w t h
  split
  · exact ha.val h
  exact hb.val h

def basis (o : Shape) (j : Key) : Gen Vec := do
  let z ← nilWire
  pure (fill o.1 fun i => if i = j then 0 else z)

def identity (o : Shape) : Gen Mat := do
  let z ← nilWire
  pure (fill o.2 fun ij => if ij.1 = ij.2 then 0 else z)

def invColumn (o : Shape) (r : Mat) (j : Key) : Gen Vec := do
  let v ← basis o j
  solve o o.1 r v

def insertCol (o : Shape) (r : Mat) (j : Key) (w : Mat) : Gen Mat := do
  let a ← invColumn o r j
  pure (fill o.2 fun ij => if ij.2 = j then get ij.1 a else get ij w)

def inverse (o : Shape) (r : Mat) := scan (insertCol o r) [] o.1

theorem basis_build : Build (fun t : Shape × Key => basis t.1 t.2) := by
  unfold basis
  apply Build.seq nil_build
  apply Safe.pure
  apply fill_safe
  · safe_gen
  apply Safe.choose <;> safe_gen

theorem identity_build : Build identity := by
  change Build (fun o => identity o)
  unfold identity
  apply Build.seq nil_build
  apply Safe.pure
  apply fill_safe
  · safe_gen
  apply Safe.choose <;> safe_gen

theorem invColumn_build : Build (fun t : Shape × Mat × Key => invColumn t.1 t.2.1 t.2.2) := by
  unfold invColumn
  apply Build.seq (basis_build.comp (Safe.id.fst.pair Safe.id.snd.snd))
  have h : Safe (fun t : (Shape × Mat × Key) × Vec =>
      (t.1.1,t.1.1.1,t.1.2.1,t.2)) := by safe_gen
  have h' := solve_build.comp h
  dsimp only at h' ⊢
  exact h'

theorem insertCol_build : Build (fun t : (Shape × Mat) × Key × Mat =>
    insertCol t.1.1 t.1.2 t.2.1 t.2.2) := by
  unfold insertCol
  apply Build.seq (invColumn_build.comp
    (Safe.id.fst.fst.pair (Safe.id.fst.snd.pair Safe.id.snd.fst)))
  apply Safe.pure
  apply fill_safe
  · safe_gen
  apply Safe.choose <;> safe_gen

theorem inverse_build : Build (fun t : Shape × Mat => inverse t.1 t.2) := by
  unfold inverse
  apply scan_build
  · safe_gen
  · exact Safe.nil
  exact insertCol_build

variable {n : ℕ} {R : Emit.Wires (Emit.Index n)} {r : Mat}

theorem key_mem (i : Emit.Index n) : key i ∈ (shape n).1 :=
  List.mem_map_of_mem ((Emit.order n).complete _)

theorem slot_mem (i : Emit.Index n × Emit.Index n) : slot i ∈ (shape n).2 :=
  List.mem_map_of_mem (((Emit.order n).prod (Emit.order n)).complete _)

theorem send_basis (j : Emit.Index n) :
    Sends (Emit.basisVector j) (basis (shape n) (key j)) (Agrees key) := by
  unfold Emit.basisVector basis
  apply send_zero.bind
  rintro z _ rfl
  apply Sends.pure
  intro i
  simp only [get_fill (key_mem i),key_inj.eq_iff]

theorem send_identity (n : ℕ) :
    Sends (Emit.identity (Emit.Index n)) (identity (shape n)) (Agrees slot) := by
  unfold Emit.identity identity
  apply send_zero.bind
  rintro z _ rfl
  apply Sends.pure
  intro ij
  rw [get_fill (slot_mem ij)]
  simp only [slot,key_inj.eq_iff]

theorem send_invColumn (hr : Agrees slot R r) (j : Emit.Index n) :
    Sends (Emit.invColumn (Emit.order n) R j) (invColumn (shape n) r (key j)) (Agrees key) := by
  unfold Emit.invColumn invColumn
  apply (send_basis j).bind
  intro V v hv
  exact (send_solve (Emit.order n).indices hr hv).weaken (fun _ _ h => h.1)

theorem send_columns (hr : Agrees slot R r) (js : List (Emit.Index n)) :
    Sends (columns (Emit.order n) R js) (scan (insertCol (shape n) r) [] (js.map key))
      (Agrees slot) := by
  induction js with
  | nil => exact fun _ => ⟨fun _ => rfl,rfl⟩
  | cons j js ih =>
    rw [columns,List.map_cons,scan]
    apply ih.bind
    intro W w hw
    unfold insertCol
    apply (send_invColumn hr j).bind
    intro V v hv
    apply Sends.pure
    intro ij
    rw [get_fill (slot_mem ij)]
    simp only [slot,key_inj.eq_iff]
    split
    · exact hv _
    exact hw _

theorem send_inverse (hr : Agrees slot R r) :
    Sends (Emit.inverse (Emit.order n) R) (inverse (shape n) r) (Agrees slot) :=
  send_columns hr (Emit.order n).indices

end PlanarHgas.BitModel.Builder
