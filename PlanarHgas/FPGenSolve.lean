import PlanarHgas.FPGenPivot

/-! The forward and reverse passes realize the original recursive
solve. The retained vector records its own ordered list of keys. -/
namespace PlanarHgas.BitModel.Builder
open Slp

def back (p : Pivot) (y : Vec) : Gen (Key × ℕ) := do
  let h ← summation (y.map Prod.fst) fun i => emit .mul (get i p.2.1) (get i y)
  let a ← emit .sub p.2.2 h
  let z ← emit .div a (get p.1 p.2.1)
  pure (p.1,z)

private def rear (t : Unit × Pivot × Vec × Unit) : Gen ((Key × ℕ) × Unit) := do
  let r ← back t.2.1 t.2.2.1
  pure (r,())

def solve (o : Shape) (ks : List Key) (r : Mat) (v : Vec) : Gen Vec := do
  let ps ← descend (forward o) (r,v) ks
  let z ← pass rear () () ps
  pure z.1

private theorem back_build : Build (fun t : Pivot × Vec => back t.1 t.2) := by
  unfold back
  apply Build.seq
  · apply sum_build
    · exact Safe.id.snd.mapWith Safe.id.snd.fst
    apply emit_build <;> safe_gen
  apply Build.seq
  · apply emit_build <;> safe_gen
  apply Build.seq
  · apply emit_build <;> safe_gen
  apply Safe.pure
  safe_gen

private theorem rear_build : Build rear :=
  (back_build.comp (Safe.id.snd.fst.pair Safe.id.snd.snd.fst)).map
    (Safe.id.snd.pair Safe.unit)

theorem solve_build : Build (fun t : Shape × List Key × Mat × Vec =>
    solve t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold solve
  apply Build.seq
  · apply descend_build
    · safe_gen
    · safe_gen
    apply forward_build <;> safe_gen
  exact ((pass_build rear_build).comp (Safe.unit.pair (Safe.id.snd.pair Safe.unit))).map
    Safe.id.snd.fst

theorem solve_cons (o : Shape) (j : Key) (js : List Key) (r : Mat) (v : Vec) :
    solve o (j::js) r v = (do
      let w ← pivotRow o r j
      let d ← rhs o r v j
      let u ← reduceMatrix o r j w
      let g ← reduceVector o r v j w d
      let y ← solve o js u g
      let z ← back (j,w,d) y
      pure (z::y)) := by
  funext s
  rw [solve,descend]
  simp only [StateT.bind,bind,StateT.pure,pure]
  rfl

theorem send_eliminate {a b c d i j k l : ℕ}
    (ha : a = i) (hb : b = j) (hc : c = k) (hd : d = l) :
    Sends (Emit.eliminate a b c d) (eliminate i j k l) Eq := by
  unfold Emit.eliminate eliminate
  apply (send_read .div hb hc).bind
  rintro z _ rfl
  apply (send_read .mul (rfl : z = z) hd).bind
  rintro w _ rfl
  exact send_read .sub ha rfl

variable {n : ℕ} {R : Emit.Wires (Emit.Index n)} {V W : Emit.Index n → ℕ} {r : Mat} {v w : Vec}

theorem send_pivot (hr : Agrees slot R r) (j : Emit.Index n) :
    Sends (Emit.pivotRow (Emit.order n) R j) (pivotRow (shape n) r (key j)) (Agrees key) := by
  unfold Emit.pivotRow pivotRow
  apply send_table key_inj
  intro k
  apply send_sum key
  intro i
  exact send_read .mul (hr (i,j)) (hr (i,k))

theorem send_rhs (hr : Agrees slot R r) (hv : Agrees key V v) (j : Emit.Index n) :
    Sends (Emit.dot (Emit.order n) (Emit.column R j) V) (rhs (shape n) r v (key j)) Eq := by
  unfold rhs
  apply send_sum key
  intro i
  exact send_read .mul (hr (i,j)) (hv i)

theorem send_redMat (hr : Agrees slot R r) (hw : Agrees key W w) (j : Emit.Index n) :
    Sends (Emit.reduceMatrix (Emit.order n) R j W) (reduceMatrix (shape n) r (key j) w)
      (Agrees slot) := by
  unfold Emit.reduceMatrix reduceMatrix
  apply send_table slot_inj
  intro ij
  exact send_eliminate (hr ij) (hr (ij.1,j)) (hw j) (hw ij.2)

theorem send_redVec (hr : Agrees slot R r) (hv : Agrees key V v) (hw : Agrees key W w)
    (j : Emit.Index n) (d : ℕ) :
    Sends (Emit.reduceVector (Emit.order n) R V j W d)
      (reduceVector (shape n) r v (key j) w d) (Agrees key) := by
  unfold Emit.reduceVector reduceVector
  apply send_table key_inj
  intro i
  exact send_eliminate (hv i) (hr (i,j)) (hw j) rfl

def Ordered (js : List (Emit.Index n)) (V : Emit.Index n → ℕ) (v : Vec) :=
  Agrees key V v ∧ v.map Prod.fst = js.map key

theorem send_back {js : List (Emit.Index n)} (hw : Agrees key W w) (hv : Ordered js V v)
    (j : Emit.Index n) (d : ℕ) :
    Sends (Emit.back js j W d V)
      (do let z ← back (key j,w,d) v; pure (z::v)) (Ordered (j::js)) := by
  unfold Emit.back back
  simp only [bind_assoc,pure_bind,hv.2]
  have h : Sends (Emit.sum js (fun k => Emit.gate .mul (W k) (V k)))
      (summation (js.map key) fun i => emit .mul (get i w) (get i v)) Eq :=
    send_sum key (fun i => send_read .mul (hw i) (hv.1 i))
  apply h.bind
  rintro z _ rfl
  apply (send_emit .sub d z).bind
  rintro a _ rfl
  apply (send_read .div (rfl : a = a) (hw j)).bind
  rintro b _ rfl
  exact Sends.pure ⟨hv.1.cons key_inj j b,by simp [hv.2]⟩

theorem send_solve (js : List (Emit.Index n)) (hr : Agrees slot R r) (hv : Agrees key V v) :
    Sends (Emit.solve (Emit.order n) js R V) (solve (shape n) (js.map key) r v)
      (Ordered js) := by
  induction js generalizing R V r v with
  | nil => exact fun _ => ⟨⟨fun _ => rfl,rfl⟩,rfl⟩
  | cons j js ih =>
    rw [Emit.solve,List.map_cons,solve_cons]
    apply (send_pivot hr j).bind
    intro W w hw
    apply (send_rhs hr hv j).bind
    rintro d _ rfl
    apply (send_redMat hr hw j).bind
    intro U u hu
    apply (send_redVec hr hv hw j d).bind
    intro G g hg
    apply (ih hu hg).bind
    intro Y y hy
    exact send_back hw hy j d

end PlanarHgas.BitModel.Builder
