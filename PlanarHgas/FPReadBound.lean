import PlanarHgas.FPReadProgram

/-! A decoded gate needs at least one framing bit. -/
namespace PlanarHgas.BitModel
open Slp Slp.Emit BitWords
open private appendGate from PlanarHgas.EmitListing
open private decodeGate from PlanarHgas.EmitBits

private theorem listed_length (xs : List Instruction) {p : Σ k, Program k}
    (h : readListing xs = some p) : p.1 = xs.length := by
  induction xs using List.reverseRecOn generalizing p with
  | nil =>
    have : some (⟨0,.one⟩ : Σ k, Program k) = some p := h
    cases this
    rfl
  | append_singleton xs g ih =>
    rw [readListing,List.foldl_append,← readListing,List.foldl_cons,List.foldl_nil] at h
    cases hu : readListing xs with
    | none => simp [hu,appendGate] at h
    | some u =>
      have hl := ih hu
      obtain ⟨k,v⟩ := u
      simp [hu,appendGate] at h
      obtain ⟨_,rfl⟩ := h
      simp only [List.length_append,List.length_singleton]
      exact congrArg (·+1) hl

private theorem decoded_length (xs : List Word) {ys : List Instruction}
    (h : xs.mapM decodeGate = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; simp [h]
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : decodeGate x <;> cases hy : xs.mapM decodeGate <;> simp [hx,hy] at h
    subst ys
    rw [List.length_cons,List.length_cons,ih hy]


theorem gate_count_le {w : Word} {n : ℕ} {p : Program n}
    (h : readProgram w = some ⟨n,p⟩) : n ≤ w.length := by
  cases hu : unpack w with
  | none => simp [readProgram,hu] at h
  | some xs =>
    cases hd : xs.mapM decodeGate with
    | none => simp [readProgram,hu,hd] at h
    | some l =>
      have hl : readListing l = some ⟨n,p⟩ := by simpa [readProgram,hu,hd] using h
      have hn : n = l.length := listed_length _ hl
      rw [hn,decoded_length xs hd,← pack_unpack hu,length_pack]
      exact Nat.le_add_left ..

theorem gateCount_fp : FP (fun w => (readProgram w).map Sigma.fst) := by
  apply (readProgram_fp.mapOption FP.id.length).congr
  intro w
  cases readProgram w with
  | none => rfl
  | some p => simp [code]

end PlanarHgas.BitModel
