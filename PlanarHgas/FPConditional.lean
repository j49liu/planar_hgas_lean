import PlanarHgas.FPWeighted
import PlanarHgas.FPTraceWeights
import PlanarHgas.ConditionalSign

/-! The separation hypothesis of Remark 7.7 is needed only for correctness.
Polynomial runtime of the bounded-precision algorithm holds unconditionally. -/
namespace PlanarHgas.BitModel
open BitWords DenseRat Polynomial

theorem Small.evaluate {A : Type} [Width A] {f : A → ℕ} (hf : Small f) (q : ℕ[X]) :
    Small (fun x => q.eval (f x)) := by
  induction q using Polynomial.induction_on with
  | C a => simp only [eval_C]; exact .const _
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X] at ih ⊢
    exact ih.mul hf

abbrev SumData := Word × ℚ × List Summand

theorem sumLength : Small (fun t : SumData => t.1.length) :=
  ⟨FP.id.fst.length, X,fun t => by rw [eval_X]; exact (length_le _).trans (Nat.le_add_right ..)⟩

theorem estimate_fp (q : ℕ[X]) : FP (fun t : SumData =>
    estimate t.2.1 t.2.2 (precisionFor t.1.length (q.eval t.1.length))) := by
  have hn := (sumLength.add sumLength).add ((sumLength.evaluate q).add (.const 2))
  have hs : FP (fun v : SumData × Summand =>
      v.2.1 * DenseRat.approx v.2 (precisionFor v.1.1.length (q.eval v.1.1.length))) :=
    FP.id.snd.fst.qmul (FP.id.snd.approx (hn.compFP FP.id.fst))
  exact FP.id.snd.fst.qadd (rationalSum_fp.comp (FP.id.snd.snd.mapWith hs))


theorem approxNegative_fp (q : ℕ[X]) : FP (approxNegative q) := by
  have ht := ((sumLength.evaluate q).add (.const 1)).qtwo
  have hh := (estimate_fp q).qlt ((FP.const 1).qdiv ht).qneg
  have h := (checks_fp.comp FP.id.snd.snd).and hh
  apply (readAlg_fp.option (.const false) h).congr
  intro w
  unfold approxNegative
  cases readAlg w with
  | none => rfl
  | some t => cases t; rfl

theorem conditional_inP {q : ℕ[X]} (hq : Separated q) : RunsInP algsum :=
  ⟨_,approxNegative_fp q,approxNegative_spec hq⟩

theorem separation_consequences {q : ℕ[X]} (hq : Separated q) :
    RunsInP hgas ∧ RunsInP intsign ∧ RunsInP qhgas ∧ RunsInP ssr := by
  have h := conditional_inP hq
  exact ⟨hgas_reduces_algsum.inP h,intsign_reduces_algsum.inP h,
    qhgas_reduces_algsum.inP h,ssr_reduces.inP h⟩

end PlanarHgas.BitModel
