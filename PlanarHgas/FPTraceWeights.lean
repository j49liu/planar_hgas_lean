import PlanarHgas.FPReverse
import PlanarHgas.BitZero

/-! Bit costs for the rational approximations in the trace test.
The bisection count and exponents are bounded in value, including on
labels which fail the validity test. -/
namespace PlanarHgas.BitModel
open Polynomial DenseRat Subdivision TraceTest

theorem round_rat_fp : FP (fun x : ℚ => round x) := by
  have hm := (FP.id (A := ℚ)).qadd (.const (1/2))
  apply (hm.num.idiv hm.den.toInt).congr
  intro x
  rw [round_eq,Rat.floor_def']

theorem Small.coarse : Small DenseRat.coarse :=
  (((FP.id (A := Summand)).snd.snd.fst.num.natAbs.size.maximum
    FP.id.snd.snd.snd.num.natAbs.size)).add (.const 1)

variable {A : Type} [Width A] [HasFuel A] {s t : A → Summand} {d b k : A → ℕ}

theorem FP.approx (hs : FP s) (hb : Small b) :
    FP (fun x => DenseRat.approx (s x) (b x)) := by
  let step := fun t : A × ℚ × ℚ => halveLabel (s t.1).2.1 t.2.1 t.2.2
  have hf : FP step := halveLabel_fp.comp ((hs.comp FP.id.fst).snd.fst.pair FP.id.snd)
  have he (x : A) (j : ℕ) : (fun y => step (x,y))^[j] (s x).2.2 =
      bisectLabel (s x).2.1 (s x).2.2.1 (s x).2.2.2 j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,bisectLabel]
  have hn := (Small.coarse.compFP hs).add hb
  obtain ⟨p,hp⟩ := hn.bound
  obtain ⟨q,hq⟩ := hs.snd.snd.output
  apply (hn.fp.iterate hs.snd.snd hf p (C 8*(q+q+C 2*p)+C 12) hp ?_).fst.congr
    (fun x => congrArg Prod.fst (he x _))
  intro x j hj
  rw [he,eval_add,eval_mul,eval_C,eval_add,eval_add,eval_mul,eval_C,eval_C]
  have h := hq x
  change bits (s x).2.2.1 + bits (s x).2.2.2 ≤ _ at h
  have hl := (sized_bits (s x).2.2.1).mono (show _ ≤ q.eval (bits x) by omega)
  have hr := (sized_bits (s x).2.2.2).mono (show _ ≤ q.eval (bits x) by omega)
  obtain ⟨hx,hy⟩ := bisect_size (s x).2.1 hl hr j
  apply (Nat.add_le_add (bits_sized hx) (bits_sized hy)).trans
  have := hp x
  omega

theorem Small.qtwo (hb : Small b) : FP (fun x => (2:ℚ)^(b x)) := by
  apply hb.powTwo.toRat.congr
  simp

theorem FP.pairMid (hs : FP s) (ht : FP t) (hk : Small k) (hb : Small b) :
    FP (fun x => DenseRat.pairMid (s x) (t x) (k x) (b x)) := by
  have he := (Small.coarse.compFP hs).maximum (Small.coarse.compFP ht)
  have hi := hk.add (.const 1)
  have hm := ((hb.add (.const 2)).add hi).add ((he.add (.const 1)).mul hi)
  exact (hs.approx hm).qmul ((ht.approx hm).qpow hk)

omit [HasFuel A] in
theorem Small.weightBits (hs : FP s) (hd : Small d) (hb : Small b) :
    Small (fun x => TraceTest.weightBits (s x) (d x) (b x)) :=
  (hb.add ((Small.coarse.compFP hs).mul hd)).add (.const 1)

theorem FP.weights (hs : FP s) (hd : Small d) (hb : Small b) :
    FP (fun x => List.ofFn (TraceTest.weights (s x) (d x) (b x))) := by
  have hn := hd.add (.const 1)
  have hm := ((hb.add (.const 1)).add hd).add
    (((Small.coarse.compFP hs).add (.const 1)).mul hd)
  have hu := hs.approx hm
  have hi := Small.cap (FP.id (A := A × ℕ)).snd (hd.compFP FP.id.fst)
  have hf := round_rat_fp.comp ((hb.qtwo.comp FP.id.fst).qmul ((hu.comp FP.id.fst).qpow hi))
  obtain ⟨p,hp⟩ := hn.bound
  apply (hn.fp.ofFn hf p hp).congr
  intro x
  apply congrArg List.ofFn
  funext i
  simp only [min_eq_left (Nat.le_of_lt_succ i.isLt)]
  rfl

end PlanarHgas.BitModel
