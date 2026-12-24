import PlanarHgas.FPDenseDiv
import PlanarHgas.AlgKernelHeight

/-! Bit-costed folds on pairs of rational polynomials. A common denominator
for both components is tracked to avoid multiplying the bit bound at
every addition of a rational function. -/
namespace PlanarHgas.BitModel
open DenseRat DenseRat.Height DenseRat.Binary DenseRat.Elimination DenseRat.LongDivision Polynomial

namespace FractionFP
variable {a : Fraction} {n : ℕ}

noncomputable def budget (p : ℕ[X]) :=
  let h := p*(p+1)+p
  h+h

noncomputable def output (p : ℕ[X]) :=
  let h := coefsCost (p+p+1)
  h+h

theorem bound (h : bits a ≤ n) : PairBound ((budget X).eval n) a := by
  obtain ⟨x,y⟩ := a
  rw [bits_pair] at h
  have row (u : Coefs) (hu : bits u ≤ n) : Row (inputCost n n) u :=
    input ((length_le u).trans hu)
      (fun z hz => (sized_bits z).mono ((bits_mem hz).trans hu))
  obtain ⟨d,hd,hd',hx⟩ := row x (by omega)
  obtain ⟨e,he,he',hy⟩ := row y (by omega)
  have hm : (budget X).eval n = inputCost n n + inputCost n n := by
    simp [budget,inputCost]
  rw [hm]
  exact ⟨d*e,Nat.mul_pos hd he,by rw [pow_add]; exact Nat.mul_le_mul hd' he',
    hx.mono (dvd_mul_right ..) (Nat.le_add_right ..),
    hy.mono (dvd_mul_left ..) (Nat.le_add_left ..)⟩

theorem bits_le {p : ℕ[X]} (h : PairBound (p.eval n) a) :
    bits a ≤ (output p).eval n := by
  obtain ⟨x,y⟩ := a
  obtain ⟨d,hd,hd',hx,hy⟩ := h
  have aux (u : Coefs) (hu : Bound d (p.eval n) u) :
      bits u ≤ (coefsCost (p+p+1)).eval n := by
    apply coefs_le
    rw [eval_add,eval_add,eval_one]
    refine ⟨hu.len.trans (by omega),Fits.of_mem (by omega) ?_⟩
    exact Row.bits (show Row (p.eval n) u from ⟨d,hd,hd',hu⟩)
  rw [bits_pair,output,eval_add]
  exact Nat.add_le_add (aux _ hx) (aux _ hy)

theorem fold_fp {op : Fraction → Fraction → Fraction}
    (hf : FP (fun t : Fraction × Fraction => op t.1 t.2))
    (hc : ∀ {x y k l}, PairBound k x → PairBound l y → PairBound (k+l+1) (op x y)) :
    FP (fun t : Fraction × List Fraction => t.2.foldr op t.1) := by
  let p := budget X
  refine FP.reduce (f := fun t : (Fraction × List Fraction) × Fraction × Fraction =>
      op t.2.1 t.2.2) FP.id.snd FP.id.fst (hf.comp FP.id.snd)
      (output (p+(p+1)*X)) ?_
  rintro ⟨x,xs⟩ s hs
  let n := bits (x,xs)
  have he (l : List Fraction) (hl : l <:+ xs) :
      PairBound (p.eval n+(p.eval n+1)*l.length) (l.foldr op x) := by
    induction l with
    | nil =>
      rw [List.length_nil,mul_zero,add_zero]
      exact bound (Nat.le_add_right ..)
    | cons y l ih =>
      have hy : bits y ≤ n := ((bits_mem (List.mem_cons_self : y ∈ y::l)).trans
          (bits_suffix hl)).trans (Nat.le_add_left ..)
      rw [List.foldr_cons,List.length_cons,Nat.mul_succ]
      have hr := hc (bound hy) (ih ((List.suffix_cons y l).trans hl))
      change PairBound (p.eval n + _ + 1) _ at hr
      exact hr.mono (by omega)
  apply bits_le
  rw [eval_add,eval_mul,eval_add,eval_one,eval_X]
  exact (he s hs).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((length_le s).trans ((bits_suffix hs).trans (Nat.le_add_left ..)))) _)

end FractionFP

theorem weighted_fp : FP (fun t : ℚ × Fraction => weighted t.1 t.2) :=
  (scale_fp.comp (FP.id.fst.pair FP.id.snd.fst)).pair FP.id.snd.snd

theorem combine_fp : FP (fun t : Fraction × Fraction => combine t.1 t.2) :=
  (add_fp.comp ((mul_fp.comp (FP.id.fst.fst.pair FP.id.snd.snd)).pair
    (mul_fp.comp (FP.id.fst.snd.pair FP.id.snd.fst)))).pair
    (mul_fp.comp (FP.id.fst.snd.pair FP.id.snd.snd))

theorem combineAll_fp : FP (fun t : Fraction × List Fraction => t.2.foldr combine t.1) :=
  FractionFP.fold_fp combine_fp (fun hx hy => hx.combine hy)

end PlanarHgas.BitModel
