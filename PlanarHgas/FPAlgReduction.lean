import PlanarHgas.FPAlgKernel
import PlanarHgas.FPAlgebraic

/-!
# ALGSUM reduces to INTSIGN in the binary cost model

The disk selection and the rational-function construction have polynomial
cost even on arbitrary parsed lists. The actual decision branch on invalid
labels uses the constant zero integral.
-/
namespace PlanarHgas.BitModel
open BitWords DenseRat

theorem offsetFraction_fp : FP offsetFraction :=
  (FP.id.cons (.const [])).pair (.const [1,0,1])

private def kernelTerm (s : Summand) : Fraction :=
  let d := selectDisk s.2.1 s.2.2.1 s.2.2.2
  weighted s.1 (rootFraction s.2.1 d.1 d.2)

private theorem kernelTerm_fp : FP kernelTerm := by
  have hd := selectDisk_fp.comp (FP.id (A := Summand)).snd
  have hr := rootFraction_fp.comp (FP.id.snd.fst.pair hd)
  apply (weighted_fp.comp (FP.id.fst.pair hr)).congr
  intro s
  rw [kernelTerm]

private theorem sumFraction_fold (b : ℚ) (ts : List Summand) :
    (ts.map kernelTerm).foldr combine (offsetFraction b) = sumFraction selectDisk b ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨c,a,l,r⟩ := t
    rw [List.map_cons,List.foldr_cons,ih,sumFraction]
    rfl

theorem sumFraction_fp :
    FP (fun t : ℚ × List Summand => sumFraction selectDisk t.1 t.2) := by
  apply (combineAll_fp.comp ((offsetFraction_fp.comp FP.id.fst).pair
    (kernelTerm_fp.map.comp FP.id.snd))).congr
  exact fun t => sumFraction_fold t.1 t.2

theorem algIntegral_fp :
    FP (fun t : ℚ × List Summand => algIntegral selectDisk t.1 t.2) := by
  have hu := weighted_fp.comp ((FP.const (-1)).pair sumFraction_fp)
  apply ((checks_fp.comp FP.id.snd).cond (integerPair_fp.comp hu)
    (.const (integerPair (offsetFraction 0)))).congr
  intro t
  rw [algIntegral]

theorem algToIntegral_fp : FP algToIntegral := by
  apply (readAlg_fp.option (.const (pairBits (GasInput.fixedPair false)))
    ((pairBits_fp.comp algIntegral_fp).comp FP.id.snd)).congr
  intro w
  unfold algToIntegral
  cases readAlg w with
  | none => rfl
  | some t => obtain ⟨b,ts⟩ := t; rfl

theorem algsum_reduces_intsign : Reduces algsum intsign :=
  ⟨algToIntegral, algToIntegral_fp, algToIntegral_spec⟩

end PlanarHgas.BitModel
