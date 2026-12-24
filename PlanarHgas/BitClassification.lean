import PlanarHgas.FPReal
import PlanarHgas.FPTrace
import PlanarHgas.FPConditional
import PlanarHgas.FPReadBound

/-! Variable-degree results on all binary words in the typed cost model.
The sign-equivalence statement does not decide membership in P. -/
namespace PlanarHgas.BitModel
open BitWords Slp.Emit

def Equivalent (P Q : Word → Prop) := Reduces P Q ∧ Reduces Q P

theorem equivalences :
    Equivalent hgas intsign ∧ Equivalent hgas algsum ∧
    Equivalent hgas qhgas ∧ Equivalent hgas hls :=
  ⟨⟨hgas_reduces_intsign,intsign_reduces_hgas⟩,
   ⟨hgas_reduces_algsum,algsum_reduces_hgas⟩,
   ⟨hgas_reduces_qhgas,qhgas_reduces_hgas⟩,
   ⟨hgas_reduces_hls,hls_reduces_hgas⟩⟩

theorem polynomial_time_equivalences :
    (RunsInP hgas ↔ RunsInP intsign) ∧ (RunsInP hgas ↔ RunsInP algsum) ∧
    (RunsInP hgas ↔ RunsInP qhgas) ∧ (RunsInP hgas ↔ RunsInP hls) :=
  ⟨hgas_inP_iff_intsign,hgas_inP_iff_algsum,qhgas_inP_iff_hgas.symm,hls_inP_iff_hgas.symm⟩

theorem sign_bounds :
    Reduces ssr hgas ∧ Reduces hgas posSLP ∧ Reduces hls posSLP ∧
    Reduces qhgas posSLP ∧ RunsInP centre :=
  ⟨ssr_reduces_hgas,hgas_reduces_posSLP,hls_reduces_posSLP,qhgas_reduces_posSLP,centre_inP⟩

end PlanarHgas.BitModel
