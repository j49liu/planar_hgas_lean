import PlanarHgas.FPRawQuery

/-! Compile a rational listing to a packed integer comparison program. -/
namespace PlanarHgas.BitModel
open Slp BitWords Compiler

def compileWords (t : List RatGate × List Unit × ℤ) : Word :=
  let s := Compiler.run t.1
  let a := lookup s.2 t.1.length
  serialize (finish (threshold (s.1,t.2),a))

theorem compileWords_fp : FP compileWords := by
  have hs : FP (fun t : List RatGate × List Unit × ℤ => Compiler.run t.1) :=
    run_fp.comp FP.id.fst
  exact serialize_fp.comp (finish_fp.comp
    ((threshold_fp.comp (hs.fst.pair FP.id.snd)).pair
      (lookup_fp.comp (hs.snd.pair FP.id.fst.length))))

theorem compileWords_spec {n : ℕ} (p : Circuit n) (q : ℕ) (σ : ℤ) :
    compileWords (ratListing p,List.replicate q (),σ) =
    Emit.programBits (Emit.compiledQuery p q σ).2 := by
  rw [Emit.compiledQuery_eq,compileWords]
  dsimp only
  rw [run_listing,ratListing_length]
  have hi := lookup_snapshot p (Fin.last n)
  rw [Fin.val_last] at hi
  rw [hi]
  change serialize (finish (threshold (raw p.compile.code,List.replicate q (),σ),
    (p.compile.wires (Fin.last n)).num.val,(p.compile.wires (Fin.last n)).den.val)) = _
  rw [← query_eq,serialize_raw]
  rfl

end PlanarHgas.BitModel
