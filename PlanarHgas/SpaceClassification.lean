import PlanarHgas.SpaceCounting
import PlanarHgas.CHClassification

/-! Polynomial-space upper bounds on raw binary words. -/
namespace PlanarHgas.BitModel
open BitWords Stack.Graph Slp.Emit

theorem posSLP_pspace : PSPACE posSLP := posSLP_CH.pspace

theorem hgas_pspace : PSPACE hgas := hgas_CH.pspace

theorem hls_pspace : PSPACE hls := hls_CH.pspace

theorem centre_pspace : PSPACE centre := centre_CH.pspace

theorem qhgas_pspace : PSPACE qhgas := qhgas_CH.pspace

theorem type_pspace (p q : ℕ) : PSPACE (qhgasAt p q) := (type_CH p q).pspace

theorem intsign_pspace : PSPACE intsign := intsign_CH.pspace

theorem algsum_pspace : PSPACE algsum := algsum_CH.pspace

theorem ssr_pspace : PSPACE ssr := ssr_CH.pspace

end PlanarHgas.BitModel
