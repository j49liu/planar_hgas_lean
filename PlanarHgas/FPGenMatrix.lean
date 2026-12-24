import PlanarHgas.FPGenRel

/-! Matrix arithmetic on register tables. The shape consists of an
ordered list of indices and its Cartesian square. -/

namespace PlanarHgas.BitModel.Builder
open Slp

abbrev Key := ℕ × ℕ
abbrev Slot := Key × Key
abbrev Shape := List Key × List Slot
abbrev Vec := Dict Key
abbrev Mat := Dict Slot

macro "safe_gen" : tactic => `(tactic|
  repeat' first
    | exact Safe.id
    | exact Safe.zero
    | exact Safe.nil
    | exact Safe.unit
    | apply Safe.get
    | apply Safe.fst
    | apply Safe.snd
    | apply Safe.pair
    | apply Safe.rev)

def product (o : Shape) (r v : Mat) : Gen Mat :=
  tab o.2 fun ij => summation o.1 fun k =>
    emit .mul (get (ij.1,k) r) (get (k,ij.2) v)

def plus (o : Shape) (r v : Mat) : Gen Mat :=
  tab o.2 fun ij => emit .add (get ij r) (get ij v)

def scale (o : Shape) (i : ℕ) (r : Mat) : Gen Mat :=
  tab o.2 fun ij => emit .mul i (get ij r)

def half : Gen ℕ := do
  let d ← emit .add 0 0
  emit .div 0 d

def average (o : Shape) (r v : Mat) : Gen Mat := do
  let a ← plus o r v
  let h ← half
  scale o h a

theorem product_build : Build (fun t : Shape × Mat × Mat => product t.1 t.2.1 t.2.2) := by
  unfold product
  apply tab_build
  · safe_gen
  apply sum_build
  · safe_gen
  apply emit_build <;> safe_gen

theorem plus_build : Build (fun t : Shape × Mat × Mat => plus t.1 t.2.1 t.2.2) := by
  unfold plus
  apply tab_build
  · safe_gen
  apply emit_build <;> safe_gen

theorem scale_build : Build (fun t : Shape × ℕ × Mat => scale t.1 t.2.1 t.2.2) := by
  unfold scale
  apply tab_build
  · safe_gen
  apply emit_build <;> safe_gen

theorem half_build {A : Type} [Width A] [Frame A] : Build (fun _ : A => half) := by
  unfold half
  apply Build.seq
  · exact emit_build _ .zero .zero
  exact emit_build _ .zero Safe.id.snd

theorem average_build : Build (fun t : Shape × Mat × Mat => average t.1 t.2.1 t.2.2) := by
  unfold average
  apply Build.seq
  · exact plus_build
  apply Build.seq
  · exact half_build
  exact scale_build.comp (Safe.id.fst.fst.fst.pair (Safe.id.snd.pair Safe.id.fst.snd))

variable {n : ℕ}
def key (i : Emit.Index n) : Key := (i.1.val,i.2.val)
def slot (i : Emit.Index n × Emit.Index n) : Slot := (key i.1,key i.2)
def shape (n : ℕ) : Shape :=
  ((Emit.order n).indices.map key,((Emit.order n).prod (Emit.order n)).indices.map slot)

theorem key_inj : Function.Injective (@key n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [key] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem slot_inj : Function.Injective (@slot n) := by
  intro a b h
  exact Prod.ext (key_inj (congrArg Prod.fst h)) (key_inj (congrArg Prod.snd h))

variable {R V : Emit.Wires (Emit.Index n)} {r v : Mat}

theorem send_product (hr : Agrees slot R r) (hv : Agrees slot V v) :
    Sends (Emit.product (Emit.order n) R V) (product (shape n) r v) (Agrees slot) := by
  unfold Emit.product product
  apply send_table slot_inj
  intro ij
  apply send_sum key
  intro i
  exact send_read .mul (hr (ij.1,i)) (hv (i,ij.2))

theorem send_plus (hr : Agrees slot R r) (hv : Agrees slot V v) :
    Sends (Emit.plus (Emit.order n) R V) (plus (shape n) r v) (Agrees slot) := by
  unfold Emit.plus plus
  apply send_table slot_inj
  exact fun ij => send_read .add (hr ij) (hv ij)

theorem send_scale (hr : Agrees slot R r) (i : ℕ) :
    Sends (Emit.scale (Emit.order n) i R) (scale (shape n) i r) (Agrees slot) := by
  unfold Emit.scale scale
  apply send_table slot_inj
  exact fun ij => send_read .mul rfl (hr ij)

theorem send_half : Sends Emit.half half Eq := by
  unfold Emit.half half
  apply (send_emit .add 0 0).bind
  rintro i _ rfl
  exact send_emit _ _ _

theorem send_average (hr : Agrees slot R r) (hv : Agrees slot V v) :
    Sends (Emit.average (Emit.order n) R V) (average (shape n) r v) (Agrees slot) := by
  unfold Emit.average average
  apply (send_plus hr hv).bind
  intro a b h
  apply send_half.bind
  rintro i _ rfl
  exact send_scale h i

end PlanarHgas.BitModel.Builder
