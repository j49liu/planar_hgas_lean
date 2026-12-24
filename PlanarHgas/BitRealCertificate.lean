import PlanarHgas.RealCertificate
import PlanarHgas.BitStabilitySize

/-!
# Binary reductions to existential real sentences

A sentence is encoded by the direction of its last comparison followed
by the gate list. The output variable of each equation is implicit in
its position. The initial equation fixes variable zero to one.
-/

namespace PlanarHgas.RealCertificate
open Slp Slp.Emit BitWords

def parse : Word → Option (Σ n, List (Atom n))
  | [] => none
  | strict :: w => (readProgram w).map fun p => ⟨p.1+1,sentence strict p.2⟩

def accepts (w : Word) := ∃ p, parse w = some p ∧ satisfiable p.2

theorem parse_bits {n : ℕ} (strict : Bool) (p : Program n) :
    parse (strict :: programBits p) = some ⟨n+1,sentence strict p⟩ := by
  simp [parse,readProgram_programBits]

/-- On a malformed program, the one-variable system 1 ≤ 0 rejects
and its strict counterpart 0 < 1 accepts. -/
def encode (strict : Bool) (w : Word) : Word :=
  match readProgram w with
  | none => [!strict]
  | some _ => strict :: w

theorem encode_length (strict : Bool) (w : Word) : (encode strict w).length ≤ w.length + 1 := by
  unfold encode
  split <;> simp

theorem encode_spec (strict : Bool) (w : Word) :
    accepts (encode strict w) ↔ if strict then posSLP w else ¬ posSLP w := by
  cases he : readProgram w with
  | none =>
    have h : parse [!strict] = some ⟨1,sentence (!strict) .one⟩ := parse_bits (!strict) .one
    have h1 : Program.one.positive := by change (0:ℤ) < 1; decide
    simp only [accepts,encode,he,h,Option.some.injEq,exists_eq_left',sentence_spec,h1]
    cases strict <;> simp [posSLP,he]
  | some p =>
    simp [accepts,encode,he,parse,sentence_spec,posSLP]

def gasSentence (strict : Bool) (w : Word) := encode strict (gasToProgram w)

theorem gasSentence_spec (strict : Bool) (w : Word) :
    accepts (gasSentence strict w) ↔ if strict then hgas w else ¬ hgas w := by
  rw [gasSentence,encode_spec,gasToProgram_spec]

theorem gasSentence_length (strict : Bool) (w : Word) :
    (gasSentence strict w).length ≤ hermiteWordBound (GasInput.integralCost w.length) + 1 :=
  (encode_length _ _).trans (Nat.succ_le_succ (gasToProgram_length _))

private theorem integral_output (w : Word) :
    ∃ (n : ℕ) (p : Program n), integralToProgram w = programBits p := by
  cases he : readPair w with
  | none => rw [integralToProgram,he]; exact ⟨_,_,rfl⟩
  | some p =>
    obtain ⟨a,d⟩ := p
    rw [integralToProgram,he]
    dsimp only
    unfold signProgram
    split <;> exact ⟨_,_,rfl⟩

/-- The two sentences differ only in the final sign atom. The number
of real variables and atoms is bounded even on malformed field inputs. -/
theorem gasSentence_size (strict : Bool) (w : Word) :
    ∃ (n : ℕ) (s : List (Atom n)), parse (gasSentence strict w) = some ⟨n,s⟩ ∧
      n ≤ hermiteWordBound (GasInput.integralCost w.length) + 1 ∧ s.length = n+1 := by
  obtain ⟨n,p,hp⟩ := integral_output (gasToIntegral w)
  change gasToProgram w = programBits p at hp
  refine ⟨n+1,sentence strict p,?_,?_,sentence_length _ _⟩
  · rw [gasSentence,hp,encode,readProgram_programBits]
    exact parse_bits _ _
  · apply Nat.succ_le_succ
    refine le_trans ?_ (gasToProgram_length w)
    rw [hp,programBits,length_pack,List.length_map,listing_length]
    exact Nat.le_add_left _ _

def hlsSentence (strict : Bool) (w : Word) := encode strict (hlsToProgram w)

theorem hlsSentence_spec (strict : Bool) (w : Word) :
    accepts (hlsSentence strict w) ↔ if strict then hls w else ¬ hls w := by
  rw [hlsSentence,encode_spec,hlsToProgram_spec]

theorem hlsSentence_length (strict : Bool) (w : Word) :
    (hlsSentence strict w).length ≤ weakWordBound (GasInput.integralCost w.length) + 1 :=
  (encode_length _ _).trans (Nat.succ_le_succ (hlsToProgram_length _))

end PlanarHgas.RealCertificate
