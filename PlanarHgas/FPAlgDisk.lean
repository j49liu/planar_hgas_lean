import PlanarHgas.FPAlgBits
import PlanarHgas.FPSpin
import PlanarHgas.ApproxSize

/-!
# Computing isolating disks in the binary cost model

A polynomial bound on the actual output width of square-free normalization
also bounds the number of bisections. The common-denominator estimate for
bisection controls the width at every intermediate iteration.
-/
namespace PlanarHgas.BitModel
open DenseRat Polynomial Subdivision

theorem simpleMonic_fp : FP simpleMonic := by
  have hs := squarefreePart_fp.comp asRat_fp
  have hc := lc_fp.comp hs
  apply (trim_fp.comp (scale_fp.comp
    (((hc.qeq (.const 0)).cond (.const 1) hc.qinv).pair hs))).congr
  simp [simpleMonic]

theorem simpleList_fp : FP simpleList := by
  have hp : FP (fun b : Coefs => DenseRat.clear (common b) b) :=
    clear_fp.comp (common_fp.pair FP.id)
  apply (hp.comp simpleMonic_fp).congr
  intro x
  rw [simpleList]

theorem diskPoly_fp : FP diskPoly := by
  have hs := squarefreePart_fp.comp asRat_fp
  exact scale_fp.comp ((lc_fp.comp hs).qinv.pair hs)

theorem sepBits_fp : FP sepBits := by
  have hp : FP (fun a : List ℤ => Newton.sigma0 (deg (asRat a)) (Slp.Emit.bits a)) :=
    sigma0_fp.comp ((deg_fp.comp asRat_fp).pair emitBits_fp)
  apply (hp.comp simpleList_fp).congr
  intro x
  rw [sepBits]

theorem widthBits_fp : FP (fun t : ℚ × ℚ => widthBits t.1 t.2) :=
  (FP.id.fst.num.natAbs.nsize.nmax FP.id.snd.num.natAbs.nsize).nadd (.const 1)

abbrev LabelData := List ℤ × ℚ × ℚ

theorem halveLabel_fp :
    FP (fun t : LabelData => halveLabel t.1 t.2.1 t.2.2) := by
  have hm : FP (fun t : LabelData => (t.2.1+t.2.2)/2) :=
    (FP.id.snd.fst.qadd FP.id.snd.snd).qdiv (.const 2)
  have hp := asRat_fp.comp (FP.id (A := LabelData)).fst
  have hz := (value_fp.comp (hp.pair hm)).qeq (.const 0)
  have ht := (FP.const 0).ilt (intervalCount_fp.comp (hp.pair (FP.id.snd.fst.pair hm)))
  have hleft := (FP.id.snd.fst.qadd hm).qdiv (.const 2)
  have hright := (hm.qadd FP.id.snd.snd).qdiv (.const 2)
  apply (hz.cond (hleft.pair hright)
    (ht.cond (FP.id.snd.fst.pair hm) (hm.pair FP.id.snd.snd))).congr
  simp [halveLabel]

theorem bisectLabel_fp {n : LabelData → ℕ} (hn : FP n) (p : ℕ[X])
    (hp : ∀ a, n a ≤ p.eval (bits a)) :
    FP (fun t : LabelData => bisectLabel t.1 t.2.1 t.2.2 (n t)) := by
  let step := fun t : LabelData × ℚ × ℚ => halveLabel t.1.1 t.2.1 t.2.2
  have hs : FP step := halveLabel_fp.comp (FP.id.fst.fst.pair FP.id.snd)
  have he (t : LabelData) (j : ℕ) :
      (fun y => step (t,y))^[j] t.2 = bisectLabel t.1 t.2.1 t.2.2 j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,bisectLabel]
  apply (hn.iterate FP.id.snd hs p (C 8*(X+X+C 2*p)+C 12) hp ?_).congr (fun t => he t _)
  intro t j hj
  rw [he,eval_add,eval_mul,eval_C,eval_add,eval_add,eval_X,eval_mul,eval_C,eval_C]
  let r := bisectLabel t.1 t.2.1 t.2.2 j
  have hw : bits t = bits t.1 + (bits t.2.1 + bits t.2.2) := rfl
  have hl : Sized (bits t) t.2.1 := (sized_bits _).mono (by omega)
  have hr : Sized (bits t) t.2.2 := (sized_bits _).mono (by omega)
  obtain ⟨hx,hy⟩ := bisect_size t.1 hl hr j
  change bits (r.1,r.2) ≤ _
  rw [bits_pair]
  apply (Nat.add_le_add (bits_sized hx) (bits_sized hy)).trans
  have := hp t
  omega

theorem selectDisk_fp :
    FP (fun t : LabelData => selectDisk t.1 t.2.1 t.2.2) := by
  obtain ⟨p,hp⟩ := (simpleList_fp.comp (FP.id (A := LabelData)).fst).output
  apply bisectLabel_fp ((widthBits_fp.comp FP.id.snd).nadd (sepBits_fp.comp FP.id.fst))
    (X+1+p*(p+C 2*p))
  intro t
  simp only [eval_add,eval_X,eval_one,eval_mul,eval_C]
  apply Nat.add_le_add
  · have hw : bits t = bits t.1 + (bits t.2.1 + bits t.2.2) := rfl
    unfold widthBits
    exact Nat.add_le_add_right (max_le ((sized_bits _).1.trans (by omega))
      ((sized_bits _).1.trans (by omega))) _
  · let a := simpleList t.1
    have hb : bits a ≤ p.eval (bits t) := hp t
    have hd : deg (asRat a) ≤ p.eval (bits t) :=
      (deg_le_length _).trans ((show (asRat a).length = a.length by simp [asRat]).le.trans
        ((length_le a).trans hb))
    have ht := (emitBits_bound a).trans hb
    have hn := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hd
    change Newton.sigma0 (deg (asRat a)) (Slp.Emit.bits a) ≤ _
    rw [Newton.sigma0,clog_succ]
    exact Nat.mul_le_mul hd (Nat.add_le_add ht (Nat.mul_le_mul_left _ hn))

end PlanarHgas.BitModel
