import PlanarHgas.FPGenBody
import PlanarHgas.FPEmitNumbers
import PlanarHgas.FPEmitCompile
import PlanarHgas.BitReductions

/-! Compile the emitted rational instructions and encode the final
integer sign query. Both signs and all input lists are allowed here,
including the degree-zero and degree-one fallbacks. -/

namespace PlanarHgas.BitModel
open BitWords Slp

namespace Builder

def configured (x : Lists) : Request :=
  let t := emitNumbers x
  request t.1 t.2.1 t.2.2.1 t.2.2.2.1 x.1 x.2

theorem configured_fp : FP configured := by
  have h := emitNumbers_fp
  have hn := h.fst.length
  have hs := shape_fp.comp h.fst
  have hd := hn.pair (h.snd.fst.pair FP.id.fst)
  have ha := (indices_fp.comp h.fst).pair (h.fst.pair (h.snd.snd.fst.pair FP.id.snd))
  have hv := ((FP.const 1).pair (hn.nsub (.const 1))).pair (FP.const ((0,0) : Key))
  exact hs.pair (hd.pair (ha.pair (h.snd.snd.snd.fst.pair hv)))

private theorem completed_replicate {n : ℕ} (hn : 0 < n) (b c k : ℕ) (d a : List ℤ) :
    completed (request (List.replicate n ()) (List.replicate b ()) (List.replicate c ())
      (List.replicate k ()) d a) =
      ratListing (Emit.approximation n b c k (read d) (read a)).code := by
  have h := completed_eq (List.replicate n ()) (List.replicate b ()) (List.replicate c ())
    (List.replicate k ()) d a (by simpa using hn)
  simp only [List.length_replicate] at h
  exact h

def generated (t : Lists × ℤ) : Word :=
  let u := emitNumbers t.1
  if 2 ≤ u.1.length then
    compileWords (completed (configured t.1),u.2.2.2.2,-t.2)
  else zeroProgram

theorem generated_fp : FP generated := by
  have h := emitNumbers_fp.comp (A := Lists × ℤ) FP.id.fst
  have hl := completed_fp.comp (configured_fp.comp (A := Lists × ℤ) FP.id.fst)
  have hc := compileWords_fp.comp (hl.pair (h.snd.snd.snd.snd.pair FP.id.snd.ineg))
  apply (((FP.const 2).nle h.fst.length).cond hc (.const zeroProgram)).congr
  intro t
  simp only [generated,decide_eq_true_eq]

theorem generated_eq (d a : List ℤ) (σ : ℤ) :
    generated ((d,a),σ) = Emit.programBits (Emit.denseQuery d a σ).2 := by
  simp only [generated,configured,emitNumbers,List.length_replicate,Emit.denseQuery]
  split
  · rename_i hn
    rw [if_pos hn,completed_replicate (by omega : 0 < Emit.degree d),compileWords_spec]
    rfl
  rename_i hn
  rw [if_neg hn]
  rfl

end Builder

theorem denseQuery_fp : FP (fun t : Lists × ℤ =>
    Emit.programBits (Emit.denseQuery t.1.1 t.1.2 t.2).2) :=
  Builder.generated_fp.congr (fun t => Builder.generated_eq t.1.1 t.1.2 t.2)

end PlanarHgas.BitModel
