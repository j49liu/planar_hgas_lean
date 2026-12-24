import PlanarHgas.FPLatticeRun

/-! Polynomial-time integer relation coefficients for minimal-polynomial recovery. -/
namespace PlanarHgas.BitModel
open Relation Lattice TraceTest

def shortCoeffs (t : List ℤ × List Unit) : List ℤ :=
  decodeRow (t.1.length,(uncons (runQ t)).elim [] Prod.fst)

theorem shortCoeffs_fp : FP shortCoeffs :=
  decodeRow_fp.comp (FP.id.fst.length.pair (runQ_fp.uncons.option (.const []) FP.id.snd.fst))

theorem shortCoeffs_eq {d : ℕ} (w : Fin (d+1) → ℤ) (b : ℕ) :
    shortCoeffs (List.ofFn w,List.replicate b ()) =
      List.ofFn (decode (short (rows w) b)) := by
  simp only [shortCoeffs,runQ,List.length_ofFn,List.length_replicate,relationMatrix_eq,
    iterate_eq (rows_integral w) (gram_pos_of_independent (rows_independent w)),
    short,rows_length]
  have h : (run (budget (d+1) b) (rows w)).length = d+1 := by simp
  cases he : run (budget (d+1) b) (rows w) with
  | nil => simp [he] at h
  | cons x xs => exact decodeRow_eq x

end PlanarHgas.BitModel
