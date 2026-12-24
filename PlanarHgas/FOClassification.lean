import PlanarHgas.FOBinary
import PlanarHgas.Semialgebraic

/-! Fixed-degree classification in the finite FO[order,BIT] schema
model. Degree zero and malformed encodings are rejected. -/

namespace PlanarHgas.Circuits.FO

open FixedField GasInput QE

theorem fixed_uniform (m : Question) (d : ℕ) :
    Decides majority (fun w => ∃ a b, FixedField.read d w = some (a,b) ∧
      m.holds (field (dense d (realCoeffs a)) (dense d (realCoeffs b)))) := by
  by_cases hd : 0 < d
  · apply decoded
    exact disc_decision m hd (regular_coefficients d false) (regular_coefficients d true)
  · apply decides_iff.mpr
    apply root_tuples_iff.mpr
    exact (Bare.const _ _ False).congr (fun w => by simp [FixedField.read,hd])

theorem gas_uniform (d : ℕ) : Decides majority (FixedField.hgas d) := fixed_uniform .gas d

theorem hls_uniform (d : ℕ) : Decides majority (FixedField.hls d) := fixed_uniform .stable d

theorem centre_uniform (d : ℕ) : Decides majority (FixedField.centre d) := fixed_uniform .centre d

theorem gas_complete {d : ℕ} (hd : Odd d) :
    Decides majority (FixedField.hgas d) ∧ Hard (FixedField.hgas d) :=
  ⟨gas_uniform d,gas_hard hd⟩

theorem hls_complete {d : ℕ} (hd : 0 < d) :
    Decides majority (FixedField.hls d) ∧ Hard (FixedField.hls d) :=
  ⟨hls_uniform d,hls_hard hd⟩

theorem centre_complete {d : ℕ} (hd : Odd d) :
    Decides majority (FixedField.centre d) ∧ Hard (FixedField.centre d) :=
  ⟨centre_uniform d,centre_hard hd⟩

end PlanarHgas.Circuits.FO
