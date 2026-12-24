import PlanarHgas.FPGenLoop

/-! Encode a signed integer by the same divisions, doublings and
odd-digit additions as the original rational emitter. -/
namespace PlanarHgas.BitModel.Builder
open Slp Polynomial

def halve (z : ℤ) : ℤ := z/2

theorem halve_safe : Safe halve := by
  refine ⟨FP.id.idiv (.const 2),?_⟩
  intro l w z hz
  exact (Nat.size_le_size (Int.natAbs_ediv_le_natAbs z 2)).trans hz

def digits : Clock → ℤ → List Bool × ℤ
  | [], z => ([],z)
  | _::xs,z =>
    let r := digits xs (halve z)
    (decide (z%2 = 0)::r.1,r.2)

private def splitStep (t : Unit × Unit × List Bool × ℤ) : Gen (Bool × ℤ) :=
  pure (decide (t.2.2.2%2 = 0),halve t.2.2.2)

private theorem split_build : Build splitStep := by
  apply Safe.pure
  refine Safe.pair ?_ (halve_safe.comp Safe.id.snd.snd.snd)
  exact ⟨(FP.id.snd.snd.snd.imod (.const 2)).ieq (.const 0),fun _ => trivial⟩

open private snoc descendStep from PlanarHgas.FPGenLoop

private theorem split_eq (xs : Clock) (z : ℤ) (s : Tape) :
    pass splitStep () z xs.reverse s = (((digits xs z).1.reverse,(digits xs z).2),s) := by
  let step := fun (_ : Unit) (x : ℤ) => (pure (decide (x%2 = 0),halve x) : Gen (Bool × ℤ))
  change pass (descendStep step) () z xs.reverse s = _
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,snoc,digits]
    simp only [List.reverse_cons]
    have ht := ih (halve z)
    change pass (descendStep step) () (halve z) xs.reverse s = _ at ht
    dsimp only [step,StateT.pure,pure] at ht ⊢
    rw [ht]

def startInt (z : ℤ) : Gen ℕ :=
  if z = 1 then pure 0 else if z = 0 then nilWire else do
    let v ← nilWire
    emit .sub v 0

def double (even : Bool) (v : ℕ) : Gen ℕ := do
  let w ← emit .add v v
  if even then pure w else emit .add w 0

def integer (xs : Clock) (z : ℤ) : Gen ℕ := do
  let b ← pass splitStep () z xs.reverse
  let u ← startInt b.2
  scan double u b.1.reverse

theorem start_build : Build startInt := by
  have h : Build (fun _ : ℤ => (do let v ← nilWire; emit .sub v 0 : Gen ℕ)) := by
    apply Build.seq nil_build
    exact emit_build _ Safe.id.snd .zero
  have k := Build.cond (FP.id.ieq (.const 1)) Safe.zero.pure
    (Build.cond (FP.id.ieq (.const 0)) nil_build h)
  simpa only [decide_eq_true_eq,startInt] using k

theorem double_build : Build (fun t : Bool × ℕ => double t.1 t.2) := by
  unfold double
  apply Build.seq (emit_build _ Safe.id.snd Safe.id.snd)
  exact Build.cond FP.id.fst.fst Safe.id.snd.pure (emit_build _ Safe.id.snd Safe.zero)

theorem integer_build : Build (fun t : Clock × ℤ => integer t.1 t.2) := by
  unfold integer
  apply Build.seq ((pass_build split_build).comp (Safe.unit.pair (Safe.id.fst.rev.pair Safe.id.snd)))
  apply Build.seq (start_build.comp Safe.id.snd.snd)
  apply scan_build
  · safe_gen
  · safe_gen
  exact double_build.comp Safe.id.snd

private theorem integer_eq (xs : Clock) (z : ℤ) :
    integer xs z = (do
      let u ← startInt (digits xs z).2
      scan double u (digits xs z).1) := by
  funext s
  simp only [integer,StateT.bind,bind,split_eq,List.reverse_reverse]

theorem send_integer (xs : Clock) (z : ℤ) :
    Sends (Emit.integer xs.length z) (integer xs z) Eq := by
  rw [integer_eq]
  induction xs generalizing z with
  | nil =>
    simp only [digits,scan,bind_pure,Emit.integer,startInt]
    split
    · exact Sends.pure rfl
    split
    · exact send_zero
    apply send_zero.bind
    rintro i _ rfl
    exact send_emit _ _ _
  | cons b xs ih =>
    rw [List.length_cons,Emit.integer,digits]
    dsimp only
    simp only [scan]
    conv => arg 2; rw [← bind_assoc]
    apply (ih (halve z)).bind
    rintro i _ rfl
    unfold double
    apply (send_emit .add i i).bind
    rintro j _ rfl
    simp only [decide_eq_true_eq]
    split
    · exact Sends.pure rfl
    exact send_emit _ _ _

end PlanarHgas.BitModel.Builder
