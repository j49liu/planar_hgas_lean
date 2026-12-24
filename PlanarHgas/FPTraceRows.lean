import PlanarHgas.FPTraceSearch
import PlanarHgas.FPTraceProduct

/-! From pairwise minimal polynomials to all rows of the trace test.
Every row exponent is bounded by the degree of the second label. -/
namespace PlanarHgas.BitModel
open DenseRat TraceTest BitWords GasInput

theorem FP.allWith {A B : Type} [Width A] [Width B] {v : A → List B} {g : A × B → Bool}
    (hv : FP v) (hg : FP g) : FP (fun x => (v x).all (fun b => g (x,b))) := by
  apply (hg.all.comp hv.attachInput).congr
  simp [Function.comp_def]

namespace FirstCoefficients

variable (h : FirstCoefficients)
include h

theorem pairEval_fp {A : Type} [Width A] [HasFuel A]
    {s t : A → Summand} {n : A → ℕ} (hs : FP s) (ht : FP t) (hn : Small n) :
    FP (fun x => pairEval (s x) (t x) (n x)) :=
  listMean_fp.comp (h.recover_fp.comp (hs.productLabel ht hn))

private theorem row_fp {A : Type} [Width A] [HasFuel A]
    {l : A → List Summand} {t : A → Summand} {k : A → ℕ}
    (hl : FP l) (ht : FP t) (hk : Small k) :
    FP (fun x => decide (((l x).map (fun s => s.1 * pairEval s (t x) (k x))).sum = 0)) := by
  have hi := (FP.id (A := A × Summand)).fst
  have hg := h.pairEval_fp FP.id.snd (ht.comp hi) (hk.compFP hi)
  exact (rationalSum_fp.comp (hl.mapWith (FP.id.snd.fst.qmul hg))).qeq (.const 0)

theorem traceRows_fp : FP (traceRows pairEval) := by
  let T := List Summand × Summand
  have hv := (FP.id (A := T)).snd.snd.fst
  have hn := Small.denseDeg.compFP (asRat_fp.comp hv)
  have hi := (FP.id (A := T × ℕ)).fst
  have hk := Small.cap FP.id.snd (hn.compFP hi)
  have hh := h.row_fp hi.fst hi.snd hk
  apply (FP.id.allWith (hn.rangeList.allWith hh)).congr
  intro l
  rw [traceRows]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  refine forall_congr' (fun t => forall_congr' (fun _ => forall_congr' (fun i =>
    forall_congr' (fun hi => ?_))))
  simp only [min_eq_left (List.mem_range.mp hi).le]

theorem isZero_fp : FP (fun t : ℚ × List Summand => TraceTest.isZero t.1 t.2) :=
  (checks_fp.comp FP.id.snd).and
    (h.traceRows_fp.comp ((FP.id.fst.pair (.const ([-1,1],0,2))).cons FP.id.snd))

theorem algZero_fp : FP algZero := by
  apply (readAlg_fp.option (.const false) (h.isZero_fp.comp FP.id.snd)).congr
  intro w
  unfold algZero
  cases readAlg w with
  | none => rfl
  | some p => cases p; rfl

theorem algZero_inP :
    RunsInP (fun w => ∃ s, readAlg w = some s ∧ (algInput s.1 s.2).hasValue 0) :=
  ⟨algZero,h.algZero_fp,algZero_spec⟩

/-- A rejected fraction cannot be identified with the zero integral. -/
theorem integralZero_inP :
    RunsInP (fun w => ∃ p, readPair w = some p ∧ (pair p).valid ∧ (pair p).value = 0) := by
  have hi := h.isZero_fp.comp ((FP.const 0).pair integralTerms_fp)
  have hz := validPair_fp.and hi
  refine ⟨_,readPair_fp.option (.const false) (hz.comp FP.id.snd),fun w => ?_⟩
  cases hw : readPair w with
  | none => simp [hw]
  | some p =>
    obtain ⟨a,d⟩ := p
    simp only [hw,Option.elim_some,Bool.and_eq_true,Option.some.injEq,exists_eq_left',validPair_spec]
    exact and_congr_right (integralZero_spec (a := a) (d := d))

theorem decideCentre_fp : FP decideCentre := by
  have hi := h.isZero_fp.comp ((FP.const 0).pair integralTerms_fp)
  have hg := rotationLists_fp.option (.const false) (hi.comp FP.id.snd)
  apply (processField_fp false hg).congr
  intro w
  cases hw : readField w with
  | none => simp [decideCentre,hw]
  | some g =>
    simp only [decideCentre,hw,Option.elim_some,Option.any_some,fieldCentre,rotation_arrays]
    cases rotation g with
    | none => rfl
    | some p => cases p; rfl

theorem centre_inP : RunsInP centre := ⟨decideCentre,h.decideCentre_fp,decideCentre_spec⟩

end FirstCoefficients
end PlanarHgas.BitModel
