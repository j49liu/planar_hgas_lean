import PlanarHgas.HermiteBack
import PlanarHgas.FPClear

/-! Integerization and encoding in the typed binary model. -/

namespace PlanarHgas.DenseRat.Binary

open BitModel BitWords

theorem castList_fp : FP asRat := FP.id.incl.map

theorem runWord_fp_of_hermite
    (h : FP (fun t : List ℤ × List ℤ => hermite t.1 t.2)) :
    FP (fun w => (runWord w).1) := by
  have hd : FP (fun t : Word × List ℤ × List ℤ => lc (asRat t.2.2)) :=
    lc_fp.comp (castList_fp.comp FP.id.snd.snd)
  have hb := (hd.qeq (.const 0)).cond (.const none) (pairBits_fp.comp (h.comp FP.id.snd)).some
  apply (readPair_fp.option (.const none) hb).congr
  intro w
  cases he : readPair w with
  | none => simp [runWord,he]
  | some t =>
    obtain ⟨a,d⟩ := t
    by_cases hd : lc (asRat d) = 0 <;> simp [runWord,he,hd,hermiteRun_eq]

end PlanarHgas.DenseRat.Binary
