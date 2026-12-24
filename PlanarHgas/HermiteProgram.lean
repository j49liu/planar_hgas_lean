import PlanarHgas.HermitePacking
import PlanarHgas.FPDenseEval

/-! Typed programs for the full elimination, including every original
operator call. A harmless nonzero denominator is used internally on the
zero-denominator branch, where the actual dimension is zero. -/

namespace PlanarHgas.DenseRat.Binary

open BitModel Elimination Polynomial Subdivision
open private resources budget from PlanarHgas.HermiteTime
open private cleared from PlanarHgas.DenseHermiteReduction

abbrev DataPair := Coefs × Coefs

structure DivisionPrograms : Prop where
  gcd : FP (fun t : DataPair => DenseRat.gcd t.1 t.2)
  rem : FP (fun t : DataPair => DenseRat.rem t.1 t.2)
  quot : FP (fun t : DataPair => DenseRat.quot t.1 t.2)

def nonzero (d : Coefs) := if lc d = 0 then [1] else d

private theorem nonzero_fp : FP nonzero := by
  apply ((lc_fp.qeq (.const 0)).cond (.const [1]) FP.id).congr
  simp [nonzero]

private theorem nonzero_ne (d : Coefs) : poly (nonzero d) ≠ 0 := by
  rw [nonzero]
  split
  · simp [poly_cons]
  exact (lc_ne_zero_iff _).mp ‹_›

private theorem nonzero_box (t : DataPair) : Box (bits t+1) (nonzero t.2) := by
  rw [nonzero]
  split
  · exact Box.singleton (Sized.one.mono (Nat.succ_pos _))
  exact coefs_box (by rw [bits_pair]; exact Nat.le_add_left _ _)

def repeated (d : Coefs) := gcd d (deriv d)

theorem DivisionPrograms.repeated_fp (h : DivisionPrograms) : FP repeated :=
  h.gcd.comp (FP.id.pair deriv_fp)

theorem DivisionPrograms.part_fp (h : DivisionPrograms) : FP squarefreePart :=
  h.quot.comp (FP.id.pair h.repeated_fp)

theorem cleared_fp : FP (fun t : Coefs × Coefs × Coefs => cleared t.1 t.2.1 t.2.2) :=
  mul_fp.comp ((sub_fp.comp
    ((mul_fp.comp ((deriv_fp.comp FP.id.snd.snd).pair FP.id.fst)).pair
    (mul_fp.comp (FP.id.snd.snd.pair (deriv_fp.comp FP.id.fst))))).pair FP.id.snd.fst)

theorem DivisionPrograms.column_fp (h : DivisionPrograms) :
    FP (fun t : Coefs × Coefs × Coefs => column t.1 t.2.1 t.2.2) :=
  h.rem.comp (cleared_fp.pair (mul_fp.comp (FP.id.fst.pair FP.id.fst)))

theorem DivisionPrograms.rhs_fp (h : DivisionPrograms) :
    FP (fun t : DataPair => rhs t.1 t.2) :=
  h.rem.comp (mul_fp.pair (mul_fp.comp (FP.id.snd.pair FP.id.snd)))

private def repeated' (x : DataPair) := repeated (nonzero x.2)
private def clock (x : DataPair) := (repeated' x).take (deg (repeated' x))

private theorem clock_length (x : DataPair) : (clock x).length = deg (repeated' x) := by
  rw [clock,List.length_take,min_eq_left (deg_le_length _)]

private theorem safePrimitive_fp (h : DivisionPrograms) :
    FP (fun x : DataPair => primitiveNum x.1 (repeated' x) (squarefreePart (nonzero x.2))) := by
  have hd : FP (fun x : DataPair => nonzero x.2) := nonzero_fp.comp FP.id.snd
  have hg : FP repeated' := h.repeated_fp.comp hd
  have hv : FP clock := hg.take (deg_fp.comp hg)
  have hp : Poly (fun n => systemWidth (n+1)) := by fun_prop
  obtain ⟨p,hp⟩ := hp
  let F := fun x : DataPair => column (repeated' x) (squarefreePart (nonzero x.2))
  let y := fun x : DataPair => rhs x.1 (repeated' x)
  have hF : FP (fun t : DataPair × Coefs => F t.1 t.2) :=
    h.column_fp.comp ((hg.comp FP.id.fst).pair
      (((h.part_fp.comp hd).comp FP.id.fst).pair FP.id.snd))
  have haux (x : DataPair) : (clock x).length ≤ p.eval (bits x) ∧
      ∃ m ≤ p.eval (bits x), Resources (clock x).length m (p.eval (bits x)) (F x) (y x) := by
    let n := bits x+1
    obtain ⟨h₁,h₂,_,_,h₅⟩ := budget n (splitWidth n) (divisionWidth (splitWidth n))
      (eliminationBits n (systemBits n n))
    have ha : Box n x.1 := coefs_box (by rw [bits_pair]; exact Nat.le_add_right _ _)
    have hD := nonzero_box x
    have hn := nonzero_ne x.2
    rw [clock_length,← hp]
    exact ⟨(factors hD.data hn).1.degree.trans h₁,n+n,h₂,resources ha hD hn h₅⟩
  have hs : Program F y clock p := ⟨hF,h.rhs_fp.comp (FP.id.fst.pair hg),hv,
    fun x => (haux x).1,fun x => (haux x).2⟩
  apply hs.solve_fp.congr
  intro x
  rw [clock_length]
  rfl

theorem DivisionPrograms.primitive_fp (h : DivisionPrograms) :
    FP (fun t : DataPair => primitiveNum t.1 (repeated t.2) (squarefreePart t.2)) := by
  apply (((lc_fp.comp FP.id.snd).qeq (.const 0)).cond (.const []) (safePrimitive_fp h)).congr
  intro t
  by_cases h0 : lc t.2 = 0
  · have hg : deg (repeated t.2) = 0 := by
      rw [deg_eq,repeated,poly_gcd,poly_deriv,(lc_eq_zero_iff _).mp h0]
      simp
    simp only [h0,decide_true,if_true,primitiveNum,hg,linearSolve]
  simp [h0,repeated',nonzero]

theorem DivisionPrograms.reduced_fp (h : DivisionPrograms) :
    FP (fun t : DataPair => reducedNum t.1 (repeated t.2) (squarefreePart t.2)) := by
  have hg : FP (fun t : DataPair => repeated t.2) := h.repeated_fp.comp FP.id.snd
  have hc := cleared_fp.comp (hg.pair ((h.part_fp.comp FP.id.snd).pair h.primitive_fp))
  have hu := sub_fp.comp ((mul_fp.comp (FP.id.fst.pair hg)).pair hc)
  have hq := h.quot.comp (hu.pair (mul_fp.comp (hg.pair hg)))
  apply (((lc_fp.comp FP.id.fst).qeq (.const 0)).cond (.const []) hq).congr
  simp [reducedNum]

theorem DivisionPrograms.hermite_fp (h : DivisionPrograms) :
    FP (fun t : List ℤ × List ℤ => hermite t.1 t.2) := by
  have hl : FP (fun t : DataPair => lc (repeated t.2)) :=
    lc_fp.comp (h.repeated_fp.comp FP.id.snd)
  have ha := scale_fp.comp (hl.pair h.reduced_fp)
  have hd := scale_fp.comp (hl.pair (h.part_fp.comp FP.id.snd))
  have hc : FP (fun t : List ℤ × List ℤ => (asRat t.1,asRat t.2)) :=
    (castList_fp.comp FP.id.fst).pair (castList_fp.comp FP.id.snd)
  apply ((clearPair_fp.comp (ha.pair hd)).comp hc).congr
  intro t
  simp only [hermite,repeated,squarefreePart]

end PlanarHgas.DenseRat.Binary
