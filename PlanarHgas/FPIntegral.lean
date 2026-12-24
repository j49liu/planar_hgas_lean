import PlanarHgas.FPLogic
import PlanarHgas.FPSpin
import PlanarHgas.FPDenseSturm
import PlanarHgas.FPQuasi

/-! Full cost of the reduction from INTSIGN to a homogeneous field, including
the Sturm validity test and the fallback for rejected inputs. -/
namespace PlanarHgas.BitModel
open BitWords DenseRat IntegralField

theorem validPair_fp : FP (fun t : Lists => validPair t.1 t.2) := by
  have h := (lc_fp.comp (asRat_fp.comp (A := Lists) FP.id.fst)).qeq (.const 0)
  have g := deg_fp.comp asRat_fp
  apply ((h.or (((g.comp FP.id.fst).nadd (.const 2)).nle (g.comp FP.id.snd))).and
    (rootFree_fp.comp (asRat_fp.comp FP.id.snd))).congr
  intro t
  simp [validPair]

theorem fieldReduce_fp : FP (fun t : Lists => fieldBits (IntegralField.reduce t.1 t.2)) := by
  apply (validPair_fp.cond builtField_fp (.const (fieldBits (build [] [1])))).congr
  intro t
  unfold IntegralField.reduce
  split <;> rfl

theorem integralToGas_fp : FP integralToGas := by
  apply (readPair_fp.option (.const (fieldBits (IntegralField.reduce [] [])))
    (fieldReduce_fp.comp FP.id.snd)).congr
  intro w
  unfold integralToGas
  cases readPair w with
  | none => rfl
  | some t => cases t; rfl

theorem intsign_reduces_hgas : Reduces intsign hgas :=
  ⟨integralToGas,integralToGas_fp,integralToGas_spec⟩


theorem intsign_reduces_qhgas : Reduces intsign qhgas :=
  intsign_reduces_hgas.trans hgas_reduces_qhgas

theorem intsign_reduces_type {p q : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) :
    Reduces intsign (qhgasAt p q) :=
  ⟨integralToType p q,(gasToType_fp p q).comp integralToGas_fp,integralToType_spec hp hq hc⟩

end PlanarHgas.BitModel
