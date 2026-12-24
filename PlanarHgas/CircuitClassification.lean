import PlanarHgas.Semialgebraic
import PlanarHgas.CircuitBinary
import PlanarHgas.CircuitHardness
import PlanarHgas.MajorityLower

/-!
# Fixed-degree classification with nonuniform circuits

The upper bound handles malformed inputs. The reductions allow the
answer to one oracle query to enter another. The AC⁰ separation uses
the lower bound proved here for majority.
-/
namespace PlanarHgas.Circuits
open FixedField GasInput QE
variable {d : ℕ}

theorem fixed_tc0 (m : Question) (hd : 0 < d) :
    TC0 (fun w => ∃ a b, FixedField.read d w = some (a,b) ∧
      m.holds (field (dense d (realCoeffs a)) (dense d (realCoeffs b)))) := by
  apply decoded_tc0
  exact disc_decision m hd (regular_coefficients d false) (regular_coefficients d true)

theorem gas_tc0 (hd : 0 < d) : TC0 (FixedField.hgas d) := fixed_tc0 .gas hd

theorem hls_tc0 (hd : 0 < d) : TC0 (FixedField.hls d) := fixed_tc0 .stable hd

theorem centre_tc0 (hd : 0 < d) : TC0 (FixedField.centre d) := fixed_tc0 .centre hd

theorem gas_classification (hd : Odd d) :
    TC0 (FixedField.hgas d) ∧ TC0Hard (FixedField.hgas d) ∧ ¬ AC0 (FixedField.hgas d) :=
  ⟨gas_tc0 hd.pos,gas_hard hd,gas_lower hd Lower.majority_lower⟩

theorem hls_classification (hd : 0 < d) :
    TC0 (FixedField.hls d) ∧ TC0Hard (FixedField.hls d) ∧ ¬ AC0 (FixedField.hls d) :=
  ⟨hls_tc0 hd,hls_hard hd,hls_lower hd Lower.majority_lower⟩

theorem centre_classification (hd : Odd d) :
    TC0 (FixedField.centre d) ∧ TC0Hard (FixedField.centre d) ∧ ¬ AC0 (FixedField.centre d) :=
  ⟨centre_tc0 hd.pos,centre_hard hd,centre_lower hd Lower.majority_lower⟩

end PlanarHgas.Circuits
