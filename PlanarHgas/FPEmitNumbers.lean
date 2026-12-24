import PlanarHgas.FPSpin
import PlanarHgas.FPPrecision
import PlanarHgas.FPAlgBits

/-! Producing all unary iteration counts from the binary integer lists. -/
namespace PlanarHgas.BitModel
open Slp Polynomial

def emitNumbers (t : List ℤ × List ℤ) :=
  let n := Emit.degree t.1
  let b := Emit.bits t.1
  let c := Emit.bits t.2
  (List.replicate n (), List.replicate b (), List.replicate c (),
    List.replicate (Newton.steps n b c) (), List.replicate (Newton.separationBits n b c) ())

theorem emitNumbers_fp : FP emitNumbers := by
  have hn : Small (fun t : Lists => Emit.degree t.1) := by
    refine ⟨deg_fp.comp (asRat_fp.comp FP.id.fst),X,fun t => ?_⟩
    rw [eval_X]
    exact (Emit.degree_le_length _).trans ((length_le _).trans (Nat.le_add_right ..))
  have hb : Small (fun t : Lists => Emit.bits t.1) :=
    ⟨emitBits_fp.comp FP.id.fst,X,fun t => by
      rw [eval_X]; exact (emitBits_bound _).trans (Nat.le_add_right ..)⟩
  have hc : Small (fun t : Lists => Emit.bits t.2) :=
    ⟨emitBits_fp.comp FP.id.snd,X,fun t => by
      rw [eval_X]; exact (emitBits_bound _).trans (Nat.le_add_left ..)⟩
  exact hn.unary.pair (hb.unary.pair (hc.unary.pair
    ((hn.steps hb hc).unary.pair (hn.separation hb hc).unary)))

end PlanarHgas.BitModel
