import PlanarHgas.FPMod
import PlanarHgas.FPReadBound
import PlanarHgas.CHTranslate

/-! Random access to the succinct table. Neither the register values over
the integers nor the exponentially long table are formed. -/
namespace PlanarHgas.BitModel
open Slp Slp.Emit BitWords CHR Polynomial

abbrev PowerInput := ℕ × ℕ × Word

theorem squares_fp : FP (fun t : PowerInput => squares t.1 (max t.2.1 1) t.2.2) := by
  let step := fun t : PowerInput × Bool × ℕ =>
    let m := max t.1.2.1 1
    (t.2.2*t.2.2 % m * (if t.2.1 then t.1.1 else 1)) % m
  have m : FP (fun t : PowerInput => max t.2.1 1) := FP.id.snd.fst.nmax (.const 1)
  have hm := m.comp (A := PowerInput × Bool × ℕ) FP.id.fst
  have hs : FP step := ((((FP.id.snd.snd.nmul FP.id.snd.snd).nmod hm).nmul
    (FP.id.snd.fst.cond FP.id.fst.fst (.const 1))).nmod hm)
  have he (t : PowerInput) (l : Word) :
      fold step t (1 % max t.2.1 1) l = squares t.1 (max t.2.1 1) l := by
    induction l with
    | nil => rfl
    | cons b xs ih => rw [squares,← ih]; rfl
  obtain ⟨p,hp⟩ := m.output
  apply (FP.id.snd.snd.reduce ((FP.const 1).nmod m) hs p ?_).congr
  · exact fun x => he x _
  intro x l _
  rw [he]
  apply le_trans _ (hp x)
  rw [bits_nat,bits_nat]
  exact Nat.add_le_add_right (Nat.size_le_size
    (squares_bound _ _ (by omega) l).le) _

theorem tableRadix_fp : FP (fun l : List RatGate => radix (cutoff l.length)) := by
  have h : Small (@List.length RatGate) := ⟨length_fp,X,fun l => by
    rw [eval_X]; exact length_le l⟩
  have hx := ((((Small.const 2).mul h).add (.const 11)).powTwo.nadd (.const 2))
  have hy := hx.nmul hx
  apply (hy.nmul hy).congr
  intro l
  rw [radix,cutoff_eq]
  ring

theorem tableLength_fp : FP (fun l : List RatGate => radix (cutoff l.length)^4) := by
  have hy := tableRadix_fp.nmul tableRadix_fp
  exact (hy.nmul hy).congr (by intro l; ring)

theorem padded_length_fp : FP (fun w => (padded w).length) := by
  apply ((readProgram_fp.mapOption tableLength_fp).getD (.const 0)).congr
  intro w
  unfold padded
  cases readProgram w with
  | none => rfl
  | some p => simp [code,table_length]

def readEntry (x : List RatGate × ℕ) : Bool :=
  let B := radix (cutoff x.1.length)
  let r := x.2 % B
  let p := x.2 / B % B
  let e := x.2 / B / B % B
  let a := x.2 / B / B / B
  if p = 0 then false else
  if e = 0 then decide (r < (ModEval.result (p,x.1)).toNat)
  else decide (r < squares a (max p 1) (natWord (e-1)))

theorem readEntry_fp : FP readEntry := by
  have hb := tableRadix_fp.comp (A := List RatGate × ℕ) FP.id.fst
  have hu := FP.id.snd.ndiv hb
  have hv := hu.ndiv hb
  have hr := FP.id.snd.nmod hb
  have hp := hu.nmod hb
  have he := hv.nmod hb
  have ha := hv.ndiv hb
  have h := ModEval.result_fp.comp (hp.pair FP.id.fst)
  have hs := squares_fp.comp (ha.pair (hp.pair (FP.natWord.comp (he.nsub (.const 1)))))
  apply ((hp.neq (.const 0)).cond (.const false)
    ((he.neq (.const 0)).cond (hr.nlt h.toNat) (hr.nlt hs))).congr
  intro x
  simp only [readEntry,decide_eq_true_eq]

theorem readEntry_eq {n : ℕ} (p : Program n) (j : ℕ) :
    readEntry (Compiler.raw p,j) = tableBit p j := by
  simp only [readEntry,Compiler.raw_length,tableBit]
  split
  · rfl
  · rename_i h
    rw [ModEval.result_eq (Nat.pos_of_ne_zero h),max_eq_left (Nat.one_le_iff_ne_zero.mpr h)]

private theorem entry_at {n : ℕ} (p : Program n) (j : ℕ) :
    (if j < (table p).length then readEntry (Compiler.raw p,j) else false) =
    (table p)[j]?.getD false := by
  rw [readEntry_eq]
  unfold CHR.table
  rw [List.length_ofFn,List.getElem?_ofFn]
  split <;> rfl

def readSafe (x : List RatGate × ℕ) :=
  if x.2 < radix (cutoff x.1.length)^4 then readEntry x else false

theorem readSafe_eq {n : ℕ} (p : Program n) (j : ℕ) :
    readSafe (Compiler.raw p,j) = FixedField.bitAt (CHR.table p) j := by
  unfold readSafe
  dsimp only
  rw [Compiler.raw_length,← table_length p]
  exact entry_at p j

theorem padded_get_fp : FP (fun a : Word × ℕ => FixedField.bitAt (padded a.1) a.2) := by
  have he : FP readSafe := by
    apply ((FP.id.snd.nlt (tableLength_fp.comp FP.id.fst)).cond
      readEntry_fp (.const false)).congr
    simp only [readSafe,decide_eq_true_eq,implies_true]
  have h := readProgram_fp.comp (A := Word × ℕ) FP.id.fst
  apply (h.option (.const false) (he.comp (FP.id.snd.pair FP.id.fst.snd))).congr
  rintro ⟨w,j⟩
  unfold padded
  dsimp only
  cases readProgram w with
  | none => rfl
  | some p =>
    rw [Option.map_some,Option.elim_some,Option.elim_some]
    exact readSafe_eq p.2 j

theorem posSLP_CH : CH posSLP :=
  posSLP_of_reader padded_length_fp padded_get_fp

end PlanarHgas.BitModel
