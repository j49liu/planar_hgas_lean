import PlanarHgas.FPDenseSturm
import PlanarHgas.FPLogic
import PlanarHgas.DenseAlgSum

/-! Interval root counts and validity of the real-root labels in ALGSUM. -/
namespace PlanarHgas.BitModel
open DenseRat

theorem intervalCount_fp :
    FP (fun t : Coefs × ℚ × ℚ => Sturm.intervalCount t.1 t.2.1 t.2.2) := by
  have h : FP (fun t : Coefs × ℚ × ℚ => [-(t.2.1*t.2.2),t.2.1+t.2.2,-1]) :=
    (FP.id.snd.fst.qmul FP.id.snd.snd).qneg.cons
      ((FP.id.snd.fst.qadd FP.id.snd.snd).cons (.const [-1]))
  exact (positive_fp.comp (FP.id.fst.pair h)).idiv (.const 4)

theorem validLabel_fp :
    FP (fun t : List ℤ × ℚ × ℚ => validLabel t.1 t.2.1 t.2.2) := by
  have hs : FP asRat := FP.id.incl.map
  have ha := hs.comp (FP.id (A := List ℤ × ℚ × ℚ)).fst
  have hl := (value_fp.comp (ha.pair FP.id.snd.fst)).qeq (.const 0)
  have hr := (value_fp.comp (ha.pair FP.id.snd.snd)).qeq (.const 0)
  have hc := (intervalCount_fp.comp (ha.pair FP.id.snd)).ieq (.const 1)
  apply ((FP.id.snd.fst.qlt FP.id.snd.snd).and (hl.not.and (hr.not.and hc))).congr
  simp [validLabel,ne_eq]

theorem checks_fp : FP checks := by
  let step := fun (s : Summand) (b : Bool) => validLabel s.2.1 s.2.2.1 s.2.2.2 && b
  have hs : FP (fun t : Summand × Bool => step t.1 t.2) :=
    (validLabel_fp.comp FP.id.fst.snd).and FP.id.snd
  apply (FP.foldr (z := true) (f := step) hs 1 (by simp)).congr
  intro ts
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    rw [List.foldr_cons,ih]
    rfl

end PlanarHgas.BitModel
