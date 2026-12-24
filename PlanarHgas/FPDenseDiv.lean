import PlanarHgas.FPDenseStep

/-! Polynomial cost of the actual quotient and remainder computations.
The common-denominator row estimate bounds every intermediate dividend.
The quotient accumulator adds at most one monomial per cancellation. -/

namespace PlanarHgas.BitModel

open DenseRat DenseRat.Binary DenseRat.Elimination DenseRat.LongDivision Subdivision Polynomial
open private term quotAux from PlanarHgas.DenseDiv
open private remAux from PlanarHgas.DenseRat

namespace DenseDivision

variable {a b : Coefs} {n : ℕ}

def rowBound (n : ℕ) := divisionBits n n + n

def accBound (n j : ℕ) :=
  let d := rowBound n
  1 + j*(d+(d+n)+1)

theorem current_box (ha : Box n a) (hb : Box n b) (mode : Bool) (j : ℕ) :
    Box (rowBound n) ((advance mode b)^[j] (a,[])).1 := by
  by_cases h : lc b = 0
  · rw [stopped (s := (a,[])) (b := b) (Or.inr (Or.inl h))]
    exact ha.mono (Nat.le_add_left ..)
  have hr : ∃ i, Rows a b i ((advance mode b)^[j] (a,[])).1 := by
    induction j with
    | zero => exact ⟨0,.first⟩
    | succ j ih =>
      obtain ⟨i,hi⟩ := ih
      rw [Function.iterate_succ_apply']
      exact advance_row hi mode
  obtain ⟨i,hi⟩ := hr
  obtain ⟨hu,hl,_⟩ := hi.bound ha.len hb.len ha.fit.mem hb.fit.mem h
  have hv := hu.mono (show rowCost n n i ≤ rowCost n n (n+1) by unfold rowCost; gcongr)
  have hbits := hv.bits
  obtain ⟨d,_,_,hd⟩ := hv
  refine ⟨hd.len.trans ?_, Fits.of_mem ?_ (fun _ hx => (hbits _ hx).mono ?_)⟩ <;>
    unfold rowBound divisionBits <;> omega

theorem acc_box (ha : Box n a) (hb : Box n b) (mode : Bool) (j : ℕ) :
    Box (accBound n j) ((advance mode b)^[j] (a,[])).2 := by
  induction j with
  | zero => exact Box.nil (by simp [accBound])
  | succ j ih =>
    let s := (advance mode b)^[j] (a,[])
    have hx : Box (rowBound n) s.1 := current_box ha hb mode j
    have ht : Box (rowBound n+(rowBound n+n)) (term s.1 b) :=
      (Box.singleton (hx.lead.div hb.lead)).shift
        ((Nat.sub_le _ _).trans ((deg_le_length _).trans hx.len))
    have he : accBound n (j+1) = accBound n j + (rowBound n+(rowBound n+n)) + 1 := by
      unfold accBound
      dsimp only
      rw [Nat.succ_mul]
      omega
    have hm : Box (accBound n (j+1)) s.2 := ih.mono (by omega)
    have hy : Box (accBound n (j+1)) (add s.2 (term s.1 b)) := he.symm ▸ ih.add ht
    rw [Function.iterate_succ_apply']
    change Box _ (advance mode b s).2
    unfold advance
    dsimp only
    split
    · exact hm
    split
    · exact hm
    split
    · exact hm
    · exact hy

private noncomputable def rowPoly (p : ℕ[X]) :=
  let i := p*(p+1)+p
  let r := i+(p+1)*(p+1+p+i+1)
  r+r+1+p

private noncomputable def accPoly (p : ℕ[X]) :=
  let r := rowPoly p
  1+p*(r+(r+p)+1)

private theorem eval_rowPoly (p : ℕ[X]) (m : ℕ) :
    (rowPoly p).eval m = rowBound (p.eval m) := by
  simp only [rowPoly,rowBound,divisionBits,rowCost,inputCost,eval_add,eval_mul,eval_one]

private theorem eval_accPoly (p : ℕ[X]) (m : ℕ) :
    (accPoly p).eval m = accBound (p.eval m) (p.eval m) := by
  simp only [accPoly,accBound,eval_rowPoly,eval_add,eval_mul,eval_one]

theorem run_fp (mode : Bool) :
    FP (fun t : Coefs × Coefs => (advance mode t.2)^[deg t.1+1] (t.1,[])) := by
  let p : ℕ[X] := X+1
  have hlim (t : Coefs × Coefs) : deg t.1+1 ≤ p.eval (bits t) := by
    obtain ⟨a,b⟩ := t
    simpa only [p,eval_add,eval_X,eval_one,bits_pair] using
      Nat.add_le_add_right (((deg_le_length a).trans (length_le a)).trans
        (Nat.le_add_right _ (bits b))) 1
  refine FP.iterate ((deg_fp.comp FP.id.fst).nadd (.const 1))
    (FP.id.fst.pair (.const [])) (advance_fp mode) p
    (coefsCost (rowPoly p)+coefsCost (accPoly p)) hlim ?_
  rintro ⟨a,b⟩ j hj
  let n := p.eval (bits (a,b))
  have ha : Box n a := by
    simp only [n,p,eval_add,eval_X,eval_one]
    exact coefs_box (Nat.le_add_right ..)
  have hb : Box n b := by
    simp only [n,p,eval_add,eval_X,eval_one]
    exact coefs_box (Nat.le_add_left ..)
  have hk : j ≤ n := hj.trans (hlim (a,b))
  let s := (advance mode b)^[j] (a,[])
  change bits (s.1,s.2) ≤ _
  rw [bits_pair,eval_add]
  apply Nat.add_le_add
  · apply coefs_le
    rw [eval_rowPoly]
    exact current_box ha hb mode j
  · apply coefs_le
    rw [eval_accPoly]
    exact (acc_box ha hb mode j).mono (show accBound n j ≤ accBound n n from
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

end DenseDivision
open DenseDivision

theorem rem_fp : FP (fun t : Coefs × Coefs => DenseRat.rem t.1 t.2) := by
  have hs := (run_fp false).comp (FP.id.fst.pair (trim_fp.comp FP.id.snd))
  apply (trim_fp.comp (finish_fp.comp hs)).congr
  rintro ⟨a,b⟩
  exact congrArg trim (rem_eq (deg a+1) a (trim b) [] (by intro; rw [deg_eq]; omega))

theorem quot_fp : FP (fun t : Coefs × Coefs => DenseRat.quot t.1 t.2) := by
  have hs := (run_fp true).comp (FP.id.fst.pair (trim_fp.comp FP.id.snd))
  apply (((lc_fp.comp FP.id.snd).qeq (.const 0)).cond (.const []) hs.snd).congr
  rintro ⟨a,b⟩
  simp only [decide_eq_true_eq,quot]
  split
  · rfl
  · rename_i hb
    have ht : lc (trim b) ≠ 0 := (lc_ne_zero_iff _).mpr
      (by rw [poly_trim]; exact (lc_ne_zero_iff _).mp hb)
    exact quot_eq (deg a+1) a (trim b) [] ht

end PlanarHgas.BitModel
