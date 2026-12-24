import PlanarHgas.FPLatticeVectors
import PlanarHgas.FPTraceSearch

/-! Construct the integer relation lattice from a list of weights.
The first coordinates form the identity matrix, and the last column is
the list of weights. Decoding takes the initial coordinates of a vector. -/

namespace PlanarHgas.BitModel.Relation
open TraceTest Lattice Polynomial

def relationMatrix (a : List ℤ) : MatrixList :=
  (List.range a.length).map fun i =>
    ((List.range a.length).map fun j => if j = i then (1:ℚ) else 0) ++ [(a[i]?.getD 0 : ℚ)]

theorem relationMatrix_fp : FP relationMatrix := by
  have hn := (FP.id (A := List ℤ)).length.range X (fun a => by rw [eval_X]; exact length_le _)
  have hi : FP (fun t : (List ℤ × ℕ) × ℕ =>
      if t.2 = t.1.2 then (1:ℚ) else 0) := by
    apply ((FP.id.snd.neq FP.id.fst.snd).cond (.const 1) (.const 0)).congr
    simp
  have ht := (hn.comp FP.id.fst).mapWith hi
  exact hn.mapWith (ht.append
    (((FP.id.fst.getElem? FP.id.snd).getD (.const 0)).incl.cons (.const [])))

theorem relationMatrix_eq {d : ℕ} (w : Fin (d+1) → ℤ) :
    relationMatrix (List.ofFn w) = matrix (rows w) := by
  rw [relationMatrix,List.length_ofFn,matrix,rows,List.map_ofFn]
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  have hi : i < d+1 := by simpa using h₂
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  simp only [List.getElem?_ofFn,hi,dif_pos,Option.getD_some,Function.comp_apply]
  rw [encode,List.ofFn_succ',List.concat_eq_append,row_last]
  congr 1
  apply List.ext_getElem
  · simp
  intro j hj hk
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn,row_first]
  simp only [Fin.ext_iff]

def decodeRow (t : ℕ × Coefs) := (t.2.take t.1).map Rat.num

theorem decodeRow_fp : FP decodeRow :=
  FP.id.num.map.comp (FP.id.snd.take FP.id.fst)

theorem decodeRow_eq {d : ℕ} (v : Vec (d+2)) :
    decodeRow (d+1,encode v) = List.ofFn (decode v) := by
  apply List.ext_getElem
  · simp [decodeRow]
  intro i hi hj
  simp only [decodeRow,encode,List.getElem_map,List.getElem_take,List.getElem_ofFn,decode]
  rfl

end PlanarHgas.BitModel.Relation
