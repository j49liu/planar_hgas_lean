import PlanarHgas.FPTraceStability
import PlanarHgas.FPLattice

/-! Polynomial-time tests for exact equality of algebraic sums and
centres, with reductions in both directions between Lyapunov stability
and strict algebraic comparison. The algorithm computes the normalized
trace of each product from its minimal polynomial. -/

namespace PlanarHgas.BitModel
open BitWords DenseRat TraceTest

theorem firstCoefficients : FirstCoefficients :=
  ⟨shortCoeffs,shortCoeffs_fp,shortCoeffs_eq⟩

theorem recover_fp : FP recover := firstCoefficients.recover_fp

theorem traceRows_fp : FP (traceRows pairEval) := firstCoefficients.traceRows_fp

theorem isZero_fp : FP (fun t : ℚ × List Summand => TraceTest.isZero t.1 t.2) :=
  firstCoefficients.isZero_fp

theorem algZero_fp : FP algZero := firstCoefficients.algZero_fp

theorem algZero_inP :
    RunsInP (fun w => ∃ s, readAlg w = some s ∧ (algInput s.1 s.2).hasValue 0) :=
  firstCoefficients.algZero_inP

theorem integralZero_inP :
    RunsInP (fun w => ∃ p, readPair w = some p ∧ (pair p).valid ∧ (pair p).value = 0) :=
  firstCoefficients.integralZero_inP

theorem decideCentre_fp : FP decideCentre := firstCoefficients.decideCentre_fp

theorem centre_inP : RunsInP centre := firstCoefficients.centre_inP

theorem algToHls_fp : FP algToHls := firstCoefficients.algToHls_fp

theorem hlsToAlg_fp : FP hlsToAlg := firstCoefficients.hlsToAlg_fp

theorem hls_reduces_algsum : Reduces hls algsum := firstCoefficients.hls_reduces_algsum

theorem algsum_reduces_hls : Reduces algsum hls := firstCoefficients.algsum_reduces_hls

theorem hls_reduces_hgas : Reduces hls hgas :=
  firstCoefficients.hls_reduces_algsum.trans algsum_reduces_hgas

theorem hgas_reduces_hls : Reduces hgas hls :=
  hgas_reduces_algsum.trans firstCoefficients.algsum_reduces_hls

theorem hls_inP_iff_algsum : RunsInP hls ↔ RunsInP algsum :=
  ⟨firstCoefficients.algsum_reduces_hls.inP,firstCoefficients.hls_reduces_algsum.inP⟩

theorem hls_inP_iff_hgas : RunsInP hls ↔ RunsInP hgas :=
  hls_inP_iff_algsum.trans hgas_inP_iff_algsum.symm

end PlanarHgas.BitModel
