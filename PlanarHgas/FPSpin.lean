import PlanarHgas.FPIndex
import PlanarHgas.FPFields
import PlanarHgas.FPDense
import PlanarHgas.IntegralFieldReduction

/-! Building the homogeneous field from the two lists of integer coefficients. -/
namespace PlanarHgas.BitModel
open BitWords Polynomial IntegralField DenseRat
open private slot from PlanarHgas.IntegralFieldReduction

theorem slot_fp : FP (fun t : List ℤ × ℕ => slot t.1 t.2) :=
  (FP.id.fst.getElem? FP.id.snd).getD (.const 0)

theorem orientation_fp : FP orientation := by
  apply (((FP.const 0).ilt (slot_fp.comp (FP.id.pair (.const 0)))).cond
    (.const (-1)) (.const 1)).congr
  intro x
  simp [orientation]

abbrev Lists := List ℤ × List ℤ

theorem numerator_fp : FP (fun t : Lists × ℕ => numerator t.1.1 t.1.2 t.2) :=
  (orientation_fp.comp FP.id.fst.snd).imul
    ((slot_fp.comp (FP.id.fst.fst.pair FP.id.snd)).iadd
      (slot_fp.comp (((FP.const 0).cons ((FP.const 0).cons FP.id.fst.fst)).pair FP.id.snd)))

def spinLists (p : Lists) : List ℚ × List ℚ :=
  ((p.1 ++ [0]).zipWith (fun u v : ℤ => ((u-v:ℤ):ℚ)) (0::p.2),
   (0::p.1).zipWith (fun u v : ℤ => ((u+v:ℤ):ℚ)) (p.2 ++ [0]))


theorem spinLists_fp : FP spinLists := by
  have h₁ : FP (fun p : Lists => p.1.zipWith (fun u v : ℤ => ((u-v:ℤ):ℚ)) p.2) :=
    FP.zipWith (FP.id.fst.isub FP.id.snd).incl
  have h₂ : FP (fun p : Lists => p.1.zipWith (fun u v : ℤ => ((u+v:ℤ):ℚ)) p.2) :=
    FP.zipWith (FP.id.fst.iadd FP.id.snd).incl
  exact (h₁.comp ((FP.id.fst.append (.const [0])).pair ((FP.const 0).cons FP.id.snd))).pair
    (h₂.comp (((FP.const 0).cons FP.id.fst).pair (FP.id.snd.append (.const [0]))))

private theorem snoc {n : ℕ} (u : Fin n → ℤ) :
    List.ofFn (Fin.snoc u 0) = List.ofFn u ++ [0] := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

private theorem cons {n : ℕ} (u : Fin n → ℤ) :
    List.ofFn (Fin.cons 0 u) = 0 :: List.ofFn u := by
  rw [List.ofFn_succ]
  simp

theorem spinLists_spec {n : ℕ} (u v : Fin (n+1) → ℤ) :
    spinLists (List.ofFn u,List.ofFn v) =
    (List.ofFn (spin u v).1,List.ofFn (spin u v).2) := by
  unfold spinLists
  dsimp only
  rw [← snoc,← cons,← snoc,← cons,zip_ofFn,zip_ofFn]
  rfl


theorem asRat_fp : FP asRat := FP.id.incl.map

theorem build_fp : FP (fun t : Lists => arrays (build t.1 t.2)) := by
  let n := fun t : Lists => deg (asRat t.2) + 1
  have hn : FP n := (deg_fp.comp (asRat_fp.comp FP.id.snd)).nadd (.const 1)
  have hp (t : Lists) : n t ≤ (X+1 : ℕ[X]).eval (bits t) := by
    rw [eval_add,eval_X,eval_one]
    have h := deg_le_length (asRat t.2)
    rw [asRat,List.length_map] at h
    exact Nat.add_le_add_right (h.trans ((length_le t.2).trans (Nat.le_add_left ..))) _
  have hu := hn.ofFn numerator_fp (X+1) hp
  have hv := hn.ofFn (slot_fp.comp (FP.id.fst.snd.pair FP.id.snd)) (X+1) hp
  apply (hn.pair (spinLists_fp.comp (hu.pair hv))).congr
  intro t
  rw [spinLists_spec]
  rfl

theorem builtField_fp : FP (fun t : Lists => fieldBits (build t.1 t.2)) :=
  writeField_fp.comp build_fp

end PlanarHgas.BitModel
