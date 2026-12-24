import PlanarHgas.FPReadGate

/-! Check register references before processing an integer program. -/
namespace PlanarHgas.BitModel
open Slp Slp.Emit Compiler BitWords Polynomial
open private appendGate from PlanarHgas.EmitListing
open private decodeGate from PlanarHgas.EmitBits

def checkedGate (s : Option (List RatGate)) (g : RatGate) :=
  s.bind fun l =>
    if g.2.1 < l.length+1 ∧ g.2.2 < l.length+1 then some (l ++ [g]) else none

theorem checkedGate_fp : FP (fun t : Option (List RatGate) × RatGate =>
    checkedGate t.1 t.2) := by
  let T := (Option (List RatGate) × RatGate) × List RatGate
  have h : FP (fun t : T => t.1.2) := FP.id.fst.snd
  have n : FP (fun t : T => t.2.length+1) := FP.id.snd.length.nadd (.const 1)
  have b := (h.snd.fst.nlt n).and (h.snd.snd.nlt n)
  apply (FP.id.fst.option (.const none)
    (b.cond (FP.id.snd.snoc h).some (.const none))).congr
  rintro ⟨_|l,g⟩
  · rfl
  · simp [checkedGate]

theorem checked_size (l : List RatGate) :
    bits (l.foldl checkedGate (some [])) ≤ bits l + 1 := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l g ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,bits_append,bits_cons,bits_nil]
    generalize l.foldl checkedGate (some []) = s at *
    cases s with
    | none => simp [checkedGate]
    | some p =>
      simp only [checkedGate,Option.bind_some,bits_some] at *
      split <;> simp
      omega


def code (p : Σ n, Program n) := raw p.2

theorem checkedGate_eq (p : Option (Σ n, Program n)) (g : Instruction) :
    checkedGate (p.map code) (fields g) = (appendGate p g).map code := by
  rcases p with _|⟨n,p⟩
  · rfl
  obtain ⟨o,i,j⟩ := g
  simp [checkedGate,fields,code,appendGate]

theorem readListing_fp : FP (fun l : List RatGate => l.foldl checkedGate (some [])) :=
  FP.foldl checkedGate_fp (X+1) (fun l => by simpa using checked_size l)

theorem readListing_eq (xs : List Instruction) :
    (xs.map fields).foldl checkedGate (some []) = (readListing xs).map code := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs g ih =>
    rw [List.map_append,List.foldl_append,ih,readListing,readListing,List.foldl_append]
    exact checkedGate_eq _ _

theorem readProgram_fp : FP (fun w => (readProgram w).map code) := by
  apply ((unpack_fp.bind decodeList_fp).bind readListing_fp).congr
  intro w
  unfold readProgram
  cases unpack w with
  | none => rfl
  | some xs =>
    simp
    cases xs.mapM decodeGate with
    | none => rfl
    | some l => exact readListing_eq l

end PlanarHgas.BitModel
