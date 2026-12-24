import PlanarHgas.FPDominated
import PlanarHgas.FPGas

/-! The four oriented affine charts for Lyapunov stability. -/
namespace PlanarHgas.BitModel
open DenseRat BitWords GasInput RayTest

def face (v : FieldLists) (s : ℚ) :=
  dominated (scale s (radial v)) (scale s (angularPoly v))

theorem face_fp : FP (fun t : FieldLists × ℚ => face t.1 t.2) :=
  dominated_fp.comp ((scale_fp.comp (FP.id.snd.pair (radial_fp.comp FP.id.fst))).pair
    (scale_fp.comp (FP.id.snd.pair (angularPoly_fp.comp FP.id.fst))))

def faces (v : FieldLists) :=
  face v 1 && face v ((-1)^(v.1+1))

theorem faces_fp : FP faces :=
  (face_fp.comp (FP.id.pair (.const 1))).and
    (face_fp.comp (FP.id.pair (paritySign_fp.comp (FP.id.fst.nadd (.const 1)))))

theorem faces_arrays (g : FieldData) : faces (arrays g) = bothFaces g.2.1 g.2.2 := by
  simp only [bothFaces,faceStable,one_pow]
  rfl

theorem reverse_array {d : ℕ} (a : Fin (d+1) → ℚ) :
    (List.ofFn a).reverse = List.ofFn (reverseCoeffs a) := by
  apply List.ext_getElem
  · simp
  · intros
    rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn,reverseCoeffs]
    congr 1
    ext
    simp [Fin.rev]


def stabilityFaces (t : FieldLists) :=
  faces t && faces (t.1,t.2.2.reverse,t.2.1.reverse)

theorem stabilityFaces_fp : FP stabilityFaces :=
  faces_fp.and (faces_fp.comp (FP.id.fst.pair
    (FP.id.snd.snd.reverse.pair FP.id.snd.fst.reverse)))

theorem stabilityFaces_arrays (g : FieldData) :
    stabilityFaces (arrays g) = raysStable g.2.1 g.2.2 := by
  rw [stabilityFaces,faces_arrays,raysStable]
  unfold arrays
  rw [reverse_array,reverse_array]
  exact congrArg _ (faces_arrays ⟨g.1,reverseCoeffs g.2.2,reverseCoeffs g.2.1⟩)

theorem invariant_hls_inP :
    RunsInP (fun w => ∃ g, readField w = some g ∧ HasDirection g ∧ Lyapunov (fieldOf g)) := by
  refine ⟨_,processField_fp false (ray_fp.and stabilityFaces_fp),fun w => ?_⟩
  cases he : readField w with
  | none => simp [he]
  | some g =>
    simp only [he,Option.elim_some,ray_arrays,stabilityFaces_arrays,Bool.and_eq_true,
      Option.some.injEq,exists_eq_left']
    have hr : hasRay g.2.1 g.2.2 = true ↔ HasDirection g := hasRay_iff_angular _ _
    rw [← hr]
    exact and_congr_right (fun hx => raysStable_spec _ _ (readField_size he).1 hx)

end PlanarHgas.BitModel
