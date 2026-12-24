import PlanarHgas.FPGenLoop

/-! Emit the pivot row, scalar right hand side, and updated system.
All loops use the keys in the supplied shape. -/
namespace PlanarHgas.BitModel.Builder
open Slp

abbrev Pivot := Key × Vec × ℕ
abbrev System := Mat × Vec

def eliminate (a c p e : ℕ) : Gen ℕ := do
  let r ← emit .div c p
  let y ← emit .mul r e
  emit .sub a y

def pivotRow (o : Shape) (r : Mat) (j : Key) : Gen Vec :=
  tab o.1 fun k => summation o.1 fun i =>
    emit .mul (get (i,j) r) (get (i,k) r)

def rhs (o : Shape) (r : Mat) (v : Vec) (j : Key) : Gen ℕ :=
  summation o.1 fun i => emit .mul (get (i,j) r) (get i v)

def reduceMatrix (o : Shape) (r : Mat) (j : Key) (w : Vec) : Gen Mat :=
  tab o.2 fun ij => eliminate (get ij r) (get (ij.1,j) r) (get j w) (get ij.2 w)

def reduceVector (o : Shape) (r : Mat) (v : Vec) (j : Key) (w : Vec) (d : ℕ) : Gen Vec :=
  tab o.1 fun i => eliminate (get i v) (get (i,j) r) (get j w) d

def forward (o : Shape) (j : Key) (s : System) : Gen (Pivot × System) := do
  let w ← pivotRow o s.1 j
  let d ← rhs o s.1 s.2 j
  let u ← reduceMatrix o s.1 j w
  let g ← reduceVector o s.1 s.2 j w d
  pure ((j,w,d),u,g)

variable {A : Type} [Width A] [Frame A] {o : A → Shape} {r : A → Mat} {v w : A → Vec}
  {j : A → Key} {a c p e : A → ℕ}

theorem eliminate_build (ha : Safe a) (hc : Safe c) (hp : Safe p) (he : Safe e) :
    Build (fun x => eliminate (a x) (c x) (p x) (e x)) := by
  unfold eliminate
  apply Build.seq (emit_build _ hc hp)
  apply Build.seq (emit_build _ Safe.id.snd (he.comp Safe.id.fst))
  exact emit_build _ (ha.comp Safe.id.fst.fst) Safe.id.snd

theorem pivot_build (ho : Safe o) (hr : Safe r) (hj : Safe j) :
    Build (fun x => pivotRow (o x) (r x) (j x)) := by
  unfold pivotRow
  apply tab_build ho.fst
  apply sum_build (ho.fst.comp Safe.id.fst)
  exact emit_build _
    ((Safe.id.snd.pair (hj.comp Safe.id.fst.fst)).get (hr.comp Safe.id.fst.fst))
    ((Safe.id.snd.pair Safe.id.fst.snd).get (hr.comp Safe.id.fst.fst))

theorem rhs_build (ho : Safe o) (hr : Safe r) (hv : Safe v) (hj : Safe j) :
    Build (fun x => rhs (o x) (r x) (v x) (j x)) := by
  unfold rhs
  apply sum_build ho.fst
  exact emit_build _ ((Safe.id.snd.pair (hj.comp Safe.id.fst)).get (hr.comp Safe.id.fst))
    (Safe.id.snd.get (hv.comp Safe.id.fst))

theorem reduceMatrix_build (ho : Safe o) (hr : Safe r) (hj : Safe j) (hw : Safe w) :
    Build (fun x => reduceMatrix (o x) (r x) (j x) (w x)) := by
  unfold reduceMatrix
  apply tab_build ho.snd
  exact eliminate_build (Safe.id.snd.get (hr.comp Safe.id.fst))
    ((Safe.id.snd.fst.pair (hj.comp Safe.id.fst)).get (hr.comp Safe.id.fst))
    ((hj.get hw).comp Safe.id.fst) (Safe.id.snd.snd.get (hw.comp Safe.id.fst))

theorem reduceVector_build (ho : Safe o) (hr : Safe r) (hv : Safe v)
    (hj : Safe j) (hw : Safe w) (he : Safe e) :
    Build (fun x => reduceVector (o x) (r x) (v x) (j x) (w x) (e x)) := by
  unfold reduceVector
  apply tab_build ho.fst
  exact eliminate_build (Safe.id.snd.get (hv.comp Safe.id.fst))
    ((Safe.id.snd.pair (hj.comp Safe.id.fst)).get (hr.comp Safe.id.fst))
    ((hj.get hw).comp Safe.id.fst) (he.comp Safe.id.fst)

theorem forward_build (ho : Safe o) (hj : Safe j) {s : A → System} (hs : Safe s) :
    Build (fun x => forward (o x) (j x) (s x)) := by
  unfold forward
  apply Build.seq (pivot_build ho hs.fst hj)
  apply Build.seq ((rhs_build ho hs.fst hs.snd hj).comp Safe.id.fst)
  apply Build.seq (reduceMatrix_build (ho.comp Safe.id.fst.fst) (hs.fst.comp Safe.id.fst.fst)
    (hj.comp Safe.id.fst.fst) Safe.id.fst.snd)
  apply Build.seq (reduceVector_build (ho.comp Safe.id.fst.fst.fst)
    (hs.fst.comp Safe.id.fst.fst.fst) (hs.snd.comp Safe.id.fst.fst.fst)
    (hj.comp Safe.id.fst.fst.fst) Safe.id.fst.fst.snd Safe.id.fst.snd)
  exact (((hj.comp Safe.id.fst.fst.fst.fst).pair
    (Safe.id.fst.fst.fst.snd.pair Safe.id.fst.fst.snd)).pair
    (Safe.id.fst.snd.pair Safe.id.snd)).pure

end PlanarHgas.BitModel.Builder
