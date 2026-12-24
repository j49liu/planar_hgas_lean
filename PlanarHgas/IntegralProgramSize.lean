import PlanarHgas.BitReductions
import PlanarHgas.EmitHermite

/-! Output length of the total INTSIGN to PosSLP transformation. -/

namespace PlanarHgas.BitWords

open Slp Slp.Emit

private theorem listBits_append (xs ys : List ℤ) :
    listBits (xs ++ ys) = listBits xs + listBits ys := by
  induction xs with
  | nil => simp [listBits]
  | cons x xs ih => simp [listBits, ih, add_assoc]

private theorem readInts_listBits {xs : List Word} {zs : List ℤ} (h : readInts xs = some zs) :
    listBits zs ≤ (pack xs).length := by
  unfold readInts at h
  induction xs generalizing zs with
  | nil => simp at h; subst zs; simp [listBits]
  | cons u xs ih =>
    cases hu : readInt u with
    | none => simp [hu] at h
    | some z =>
      cases he : xs.mapM readInt with
      | none => simp [hu, he] at h
      | some ys =>
        simp [hu, he] at h
        subst zs
        have hz := readInt_size hu
        have hl : z.natAbs.log2 ≤ z.natAbs.size := by
          by_cases hp : z.natAbs = 0
          · simp [hp]
          · exact ((Nat.log2_lt hp).mpr (Nat.lt_size_self _)).le
        rw [listBits, pack, List.length_append, length_frame]
        exact Nat.add_le_add (by omega) (ih he)

/-- Framing pays for every coefficient, including magnitude padding and
both encodings of zero. -/
theorem readPair_listBits {w : Word} {a d : List ℤ} (h : readPair w = some (a,d)) :
    listBits d + listBits a ≤ w.length := by
  cases hu : unpack w with
  | none => simp [readPair, hu] at h
  | some xs =>
    cases xs with
    | nil => simp [readPair, hu] at h
    | cons k ys =>
      cases hn : readNat k with
      | none => simp [readPair, hu, hn] at h
      | some n =>
        cases he : readInts ys with
        | none => simp [readPair, hu, hn, he] at h
        | some zs =>
          by_cases hle : n ≤ zs.length
          · simp [readPair, hu, hn, he, hle] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [add_comm, ← listBits_append, List.take_append_drop, ← pack_unpack hu, pack,
              List.length_append]
            exact (readInts_listBits he).trans (Nat.le_add_left _ _)
          · simp [readPair, hu, hn, he, hle] at h

theorem zeroProgram_length (L : ℕ) : zeroProgram.length ≤ hermiteWordBound L := by
  have h : 1 ≤ hermiteGateBound L := by
    unfold hermiteGateBound queryCost
    dsimp only
    omega
  refine (programBits_bound (Program.one.step .sub 0 0)).trans ?_
  unfold hermiteWordBound
  dsimp only
  gcongr

theorem signProgram_length (a d : List ℤ) :
    (signProgram a d).length ≤ hermiteWordBound (listBits d + listBits a) := by
  unfold signProgram
  split
  · rename_i h
    exact (hermite_posSLP (a := a) (d := d) (σ := 1)
      ((validPair_spec a d).mp h) (Or.inl rfl)).1
  · exact zeroProgram_length _

/-- The exact executable output has polynomial length for every input word.
Malformed inputs and invalid polynomial pairs yield a fixed rejecting program. -/
theorem integralToProgram_length (w : Word) :
    (integralToProgram w).length ≤ hermiteWordBound w.length := by
  cases he : readPair w with
  | none =>
    rw [integralToProgram, he]
    exact zeroProgram_length _
  | some p =>
    obtain ⟨a, d⟩ := p
    rw [integralToProgram, he]
    exact (signProgram_length a d).trans (hermiteWordBound_mono (readPair_listBits he))

end PlanarHgas.BitWords
