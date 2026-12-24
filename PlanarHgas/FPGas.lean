import PlanarHgas.FPIntegral
import PlanarHgas.FPClear
import PlanarHgas.BitDynamics

/-! Polynomial cost of testing invariant rays and producing the integral. -/
namespace PlanarHgas.BitModel
open DenseRat BitWords GasInput

def vertical (p : FieldLists) : ℚ × ℚ :=
  (p.2.1[p.1]?.getD 0,p.2.2[p.1]?.getD 0)

theorem vertical_fp : FP vertical :=
  ((FP.id.snd.fst.getElem? FP.id.fst).getD (.const 0)).pair
    ((FP.id.snd.snd.getElem? FP.id.fst).getD (.const 0))

theorem vertical_arrays (g : FieldData) : vertical (arrays g) =
    (g.2.1 (Fin.last g.1),g.2.2 (Fin.last g.1)) := by
  simp [vertical,arrays,Fin.last,-List.ofFn_succ]

def ray (p : FieldLists) :=
  decide ((vertical p).1 = 0) || !Sturm.rootFree (angularPoly p)

theorem ray_fp : FP ray :=
  (vertical_fp.fst.qeq (.const 0)).or (rootFree_fp.comp angularPoly_fp).not

theorem ray_arrays (g : FieldData) : ray (arrays g) = hasRay g.2.1 g.2.2 := by
  rw [ray,vertical_arrays]
  rfl

def attracts (p : FieldLists) :=
  decide ((vertical p).1 = 0 → (vertical p).2 < 0) &&
    Sturm.negativeAtRoots (angularPoly p) (radial p)

theorem attracts_arrays (g : FieldData) : attracts (arrays g) = raysAttract g.2.1 g.2.2 := by
  rw [attracts,vertical_arrays]
  rfl


theorem attracts_fp : FP attracts := by
  apply (((vertical_fp.fst.qeq (.const 0)).not.or (vertical_fp.snd.qlt (.const 0))).and
    (negativeAtRoots_fp.comp (angularPoly_fp.pair radial_fp))).congr
  intro p
  simp [attracts,imp_iff_not_or]

def gasInstance (p : FieldLists) : Lists :=
  if Odd p.1 then
    if ray p then fixedPair (attracts p) else rotate p
  else fixedPair false

theorem gasInstance_fp : FP gasInstance := by
  apply (FP.id.fst.odd.cond (ray_fp.cond (fixedPair_fp.comp attracts_fp) rotate_fp)
    (.const (fixedPair false))).congr
  simp [gasInstance]

theorem gasToIntegral_fp : FP gasToIntegral := by
  apply (processField_fp (pairBits (fixedPair false)) (pairBits_fp.comp gasInstance_fp)).congr
  intro w
  unfold gasToIntegral
  cases readField w with
  | none => rfl
  | some g =>
    rw [Option.elim_some,gasInstance,ray_arrays,attracts_arrays,rotate_arrays]
    rfl

theorem hgas_reduces_intsign : Reduces hgas intsign :=
  ⟨gasToIntegral,gasToIntegral_fp,gasToIntegral_spec⟩

theorem hgas_inP_iff_intsign : RunsInP hgas ↔ RunsInP intsign :=
  ⟨intsign_reduces_hgas.inP,hgas_reduces_intsign.inP⟩

theorem hgas_reduces_type {p q : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) :
    Reduces hgas (qhgasAt p q) :=
  hgas_reduces_intsign.trans (intsign_reduces_type hp hq hc)


def rotationLists (p : FieldLists) : Option Lists :=
  if Odd p.1 then
    if ray p then none else some (rotate p)
  else none

theorem rotationLists_fp : FP rotationLists := by
  apply (FP.id.fst.odd.cond (ray_fp.cond (.const none) rotate_fp.some) (.const none)).congr
  simp [rotationLists]

theorem rotation_arrays (g : FieldData) : rotationLists (arrays g) = rotation g := by
  rw [rotationLists,ray_arrays,rotate_arrays]
  rfl

end PlanarHgas.BitModel
