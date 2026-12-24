import PlanarHgas.FPTable
import PlanarHgas.BitClassification

/-! Counting bounds from the explicit reductions. -/
namespace PlanarHgas.BitModel
open BitWords

theorem hgas_CH : CH hgas := hgas_reduces_posSLP.inCH posSLP_CH

theorem hls_CH : CH hls := hls_reduces_posSLP.inCH posSLP_CH

theorem qhgas_CH : CH qhgas := qhgas_reduces_posSLP.inCH posSLP_CH

theorem intsign_CH : CH intsign := intsign_reduces_posSLP.inCH posSLP_CH

theorem algsum_CH : CH algsum := algsum_reduces_posSLP.inCH posSLP_CH

theorem ssr_CH : CH ssr := ssr_reduces_posSLP.inCH posSLP_CH

theorem centre_CH : CH centre := by
  obtain ⟨f,h,e⟩ := centre_inP
  exact (CH.leaf h).congr e

theorem type_CH (p q : ℕ) : CH (qhgasAt p q) :=
  (type_reduces_algsum p q).inCH algsum_CH

end PlanarHgas.BitModel
