import PlanarHgas.FPGas
import PlanarHgas.FPAlgReduction
import PlanarHgas.FPSigned

/-! Consequences for the binary languages. The forward maps are the
same total functions as in the all-word correctness proofs. -/
namespace PlanarHgas.BitModel
open BitWords

theorem algToGas_fp : FP algToGas := integralToGas_fp.comp algToIntegral_fp

theorem algsum_reduces_hgas : Reduces algsum hgas :=
  ⟨algToGas,algToGas_fp,algToGas_spec⟩

theorem algsum_reduces_qhgas : Reduces algsum qhgas :=
  ⟨algToQuasi,gasToQuasi_fp.comp algToGas_fp,algToQuasi_spec⟩

theorem algsum_reduces_type {p q : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) :
    Reduces algsum (qhgasAt p q) :=
  ⟨algToType p q,(gasToType_fp p q).comp algToGas_fp,algToType_spec hp hq hc⟩

theorem ssr_reduces_hgas : Reduces ssr hgas := ssr_reduces.trans algsum_reduces_hgas

theorem ssr_reduces_type {p q : ℕ} (hp : Odd p) (hq : Odd q) (hc : p.Coprime q) :
    Reduces ssr (qhgasAt p q) :=
  ssr_reduces.trans (algsum_reduces_type hp hq hc)

theorem hgas_consequences (h : RunsInP hgas) :
    RunsInP intsign ∧ RunsInP algsum ∧ RunsInP ssr :=
  ⟨intsign_reduces_hgas.inP h,algsum_reduces_hgas.inP h,ssr_reduces_hgas.inP h⟩

end PlanarHgas.BitModel
