import PlanarHgas.HermiteProgram
import PlanarHgas.FPDenseDiv

/-!
# Hermite reduction in the typed bit model

The program proof uses only the scalar and list primitives of
`BitModel`. The cost of each pass includes all calls of its body, on
the current accumulator. The main theorem covers all binary words.
-/

namespace PlanarHgas.DenseRat.Binary

open BitModel BitWords Polynomial
open private gcdAux from PlanarHgas.DenseDiv
open private gcd_box from PlanarHgas.HermiteGcd

private def nextPair (x : DataPair) := if lc x.1 = 0 then x else (rem x.2 x.1,x.1)

private theorem nextPair_fp : FP nextPair := by
  have hr : FP (fun t : DataPair => rem t.2 t.1) := rem_fp.comp (FP.id.snd.pair FP.id.fst)
  apply (((lc_fp.comp FP.id.fst).qeq (.const 0)).cond FP.id (hr.pair FP.id.fst)).congr
  simp [nextPair]

private theorem nextPair_eq (a b : Coefs) (k : ℕ) :
    ((nextPair^[k]) (a,b)).2 = gcdAux k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [gcdAux]
    split
    · rename_i hz
      rw [Function.iterate_fixed (show nextPair (a,b) = (a,b) by simp [nextPair,hz])]
    · rename_i hn
      rw [Function.iterate_succ_apply,show nextPair (a,b) = (rem b a,a) by simp [nextPair,hn]]
      exact ih _ _

private theorem nextPair_chain (t : DataPair) (k : ℕ) :
    ∃ j, RemChain t.2 t.1 j ((nextPair^[k]) t).2 ((nextPair^[k]) t).1 := by
  induction k with
  | zero => exact ⟨0,.start⟩
  | succ k ih =>
    obtain ⟨j,h⟩ := ih
    rw [Function.iterate_succ_apply',nextPair]
    split
    · exact ⟨j,h⟩
    · exact ⟨j+1,h.step ‹_› (Or.inl rfl)⟩

theorem gcd_program : FP (fun t : DataPair => gcd t.1 t.2) := by
  let n := fun t : DataPair => deg t.1+1
  have hn : FP n := (deg_fp.comp FP.id.fst).nadd (.const 1)
  have hl (t : DataPair) : n t ≤ (X+1 : ℕ[X]).eval (bits t) := by
    rw [eval_add,eval_X,eval_one,bits_pair]
    exact Nat.succ_le_succ (((deg_le_length _).trans (length_le _)).trans (Nat.le_add_right _ _))
  have hp : Poly fun n => gcdWidth (n+1) := by fun_prop
  obtain ⟨p,hp⟩ := hp
  have hi : FP (fun t : DataPair => nextPair^[n t] t) := by
    apply FP.iterate hn FP.id (nextPair_fp.comp FP.id.snd) (X+1) (coefsCost p+coefsCost p) hl
    intro t k _
    obtain ⟨j,h⟩ := nextPair_chain t k
    have ha : Box (bits t+1) t.1 := coefs_box (by rw [bits_pair]; exact Nat.le_add_right _ _)
    have hb : Box (bits t+1) t.2 := coefs_box (by rw [bits_pair]; exact Nat.le_add_left _ _)
    obtain ⟨hx,hy⟩ := gcd_box ha hb h
    change bits ((nextPair^[k] t).1,(nextPair^[k] t).2) ≤ _
    rw [bits_pair,eval_add]
    exact Nat.add_le_add (coefs_le (by rw [← hp]; exact hx)) (coefs_le (by rw [← hp]; exact hy))
  apply (trim_fp.comp hi.snd).congr
  intro t
  exact congrArg trim (nextPair_eq t.1 t.2 (n t))

theorem hermite_fp : FP (fun t : List ℤ × List ℤ => hermite t.1 t.2) :=
  DivisionPrograms.hermite_fp ⟨gcd_program,rem_fp,quot_fp⟩

theorem runWord_fp : FP (fun w => (runWord w).1) := runWord_fp_of_hermite hermite_fp

theorem hermite_binary :
    ∃ (t : Word → ℕ) (p : ℕ[X]), Work (fun w => (runWord w).1) t ∧
      (∀ w, t w ≤ p.eval w.length ∧ bits (runWord w).1 ≤ p.eval w.length) ∧
      ∀ w A D, readPair w = some (A,D) → intPoly D ≠ 0 →
        (runWord w).1 = some (pairBits (hermite A D)) := by
  obtain ⟨t,p,ht,hp⟩ := runWord_fp
  refine ⟨t,p.comp (C 2*X),ht,fun w => ?_,fun _ _ _ h hn => runWord_eq h hn⟩
  rw [eval_comp,eval_mul,eval_C,eval_X,← bits_word]
  exact hp w

end PlanarHgas.DenseRat.Binary
