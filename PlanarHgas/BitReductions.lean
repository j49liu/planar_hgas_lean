import PlanarHgas.BitFields
import PlanarHgas.IntegralFieldReduction
import PlanarHgas.DenseHermite
import PlanarHgas.EmitBits

/-! Total transformations between the variable-degree binary languages. -/
namespace PlanarHgas.BitWords
open DenseRat Slp Slp.Emit

def integralToGas (w : Word) : Word :=
  match readPair w with
  | none => fieldBits (IntegralField.reduce [] [])
  | some (a,d) => fieldBits (IntegralField.reduce a d)

theorem integralToGas_spec (w : Word) : intsign w ↔ hgas (integralToGas w) := by
  cases he : readPair w with
  | none =>
    obtain ⟨hn,hs⟩ := IntegralField.reduce_spec [] []
    simp only [intsign,he,integralToGas,hgas_fieldBits hn]
    unfold fieldGas
    rw [← hs]
    simp [pair,IntegralInput.accepts,IntegralInput.valid,IntegralInput.den,intPoly]
  | some p =>
    obtain ⟨a,d⟩ := p
    obtain ⟨hn,hs⟩ := IntegralField.reduce_spec a d
    simp only [intsign,he,Option.some.injEq,exists_eq_left',integralToGas,hgas_fieldBits hn]
    exact hs

def zeroProgram : Word := programBits (Program.one.step .sub 0 0)

theorem zeroProgram_reject : ¬posSLP zeroProgram := by
  rw [zeroProgram,posSLP_programBits]
  rw [Program.positive, Program.output, Program.val_new]
  simp [Op.apply]

def signProgram (a d : List ℤ) : Word :=
  if validPair a d then
    let r := hermite a d
    programBits (denseQuery r.2 r.1 1).2
  else zeroProgram

theorem signProgram_spec (a d : List ℤ) :
    (pair (a,d)).accepts ↔ posSLP (signProgram a d) := by
  by_cases hv : (pair (a,d)).valid
  · obtain ⟨hr,he,hs,_⟩ := hermite_spec a d hv
    let r := hermite a d
    have h := (dense_posSLP (d := r.2) (a := r.1) (σ := 1) hr hs (Or.inl rfl)).2
    rw [signProgram,if_pos ((validPair_spec a d).mpr hv), IntegralInput.accepts,
      and_iff_right hv, ← he]
    simpa only [Int.cast_one,one_mul] using h
  · rw [signProgram,if_neg (mt (validPair_spec a d).mp hv)]
    simp [IntegralInput.accepts,hv,zeroProgram_reject]

def integralToProgram (w : Word) : Word :=
  match readPair w with
  | none => zeroProgram
  | some (a,d) => signProgram a d

theorem integralToProgram_spec (w : Word) : intsign w ↔ posSLP (integralToProgram w) := by
  cases he : readPair w with
  | none => simp [intsign,integralToProgram,he,zeroProgram_reject]
  | some p =>
    obtain ⟨a,d⟩ := p
    simp only [intsign,he,Option.some.injEq,exists_eq_left',integralToProgram,signProgram_spec]

def gasToProgram (w : Word) : Word := integralToProgram (gasToIntegral w)

theorem gasToProgram_spec (w : Word) : hgas w ↔ posSLP (gasToProgram w) :=
  (gasToIntegral_spec w).trans (integralToProgram_spec _)

end PlanarHgas.BitWords
