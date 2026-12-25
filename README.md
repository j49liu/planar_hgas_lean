# Lean proofs for planar homogeneous stability

This repository contains the Lean 4 formalization for Jun Liu’s paper
*The complexity of deciding stability of planar homogeneous polynomial vector fields*
(December 2026). The paper cites
[proof revision 93d683e](https://github.com/j49liu/planar_hgas_lean/tree/93d683e220a660d0a7107273c6101e703d1bad33).

[**Paper (PDF, 44 pages)**](https://raw.githubusercontent.com/j49liu/planar_hgas_lean/main/paper/planar-homogeneous-stability-2612.07046v1.pdf) · [hexagon:2612.07046v1](https://hexagonmath.org/2612.07046v1) · [Paper license (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)

[Main results](PlanarHgas/MainResults.lean) · [Theorem map](#theorem-map) · [Build instructions](#reproduce-the-checks) · [Scope of verification](#scope-of-verification)

For planar homogeneous polynomial systems with rational coefficients,
how hard is it to decide whether the origin is stable? When the degree
varies and all coefficients are listed in binary, the following four
questions are equivalent under polynomial-time many-one reductions.

1. Is the origin globally asymptotically stable (HGAS₂)?
2. Is the origin Lyapunov stable (HLS₂)?
3. Is a convergent integral of a rational function over the real line positive (INTSIGN)?
4. Is a given rational linear combination of real algebraic numbers negative (ALGSUM)?

The theorem `PlanarHgas.Main.variable_degree` in
[MainResults.lean](PlanarHgas/MainResults.lean) proves the equivalence.
The same namespace contains `centres`, `fixed_odd`, `fixed_even`,
`fixed_time`, `weighted` and `weighted_complete`. The existence of a polynomial-time
algorithm for the four questions remains open.

## What the formalization covers

The proofs cover global asymptotic stability (GAS), Lyapunov stability
and centres, as well as the GAS criterion for quasi-homogeneous fields.
They also give algorithms for testing whether an algebraic sum vanishes
and for recognizing centres. At fixed degree, the circuit proofs use
logarithmic-time direct connections.

For variable degree, [BitClassification](PlanarHgas/BitClassification.lean)
proves polynomial-cost equivalence of HGAS₂, HLS₂, INTSIGN, ALGSUM and
weighted homogeneous GAS. [StackClassification](PlanarHgas/StackClassification.lean)
proves the equivalences for finite-control machines on binary stacks.
The machines also decide centre recognition and compute the reductions
to PosSLP in polynomial time. [DClassification](PlanarHgas/DClassification.lean)
proves the three-level counting bound and the inclusion in polynomial
space. The PosSLP reduction asks whether a straight-line program over
the integers produces a positive result. The formalization proves
correctness and bounds the program length by a polynomial in the input
length.

## Reproduce the checks

The only direct Lake dependency is Mathlib v4.30.0. The
[manifest](lake-manifest.json) pins it to
`c5ea00351c28e24afc9f0f84379aa41082b1188f` and pins its transitive packages.
With elan installed, run the following commands from the directory containing
`lakefile.toml`. The toolchain file selects Lean 4.30.0.

```sh
lake exe cache get
lake build
lake env lean Checks.lean
lake env lean Audit.lean
LEAN_NUM_THREADS=6 lake env leanchecker -v PlanarHgas
```

Skip the first command if the Mathlib cache is already present. The default
target [PlanarHgas.lean](PlanarHgas.lean) imports every proof module.
[Checks.lean](Checks.lean) lists 4,108 public theorems and reports the axioms
of each proof. The union is `propext`, `Classical.choice` and `Quot.sound`.
[Audit.lean](Audit.lean) also checks the logical dependencies of private
and generated declarations and rejects any additional assumption.
The last command asks Lean's kernel to replay the declarations in the
project modules with their imports loaded.

For maintenance, `python3 check_coverage.py` checks the root import
graph and the public theorem index against the sources. The optional
`--update` flag regenerates both files after a change. This script uses
only Python's standard library. The two Lean audits run independently of it.

## What the three tests say

In the namespace `PlanarHgas`, [dense](PlanarHgas/Dense.lean) takes
coefficients `a : Fin (d+1) → ℝ` in the order $x^{d-i}y^i$. The two
coefficient lists can contain zeros, including two identically zero
components. The only additional hypothesis for the three tests is $d \gt 0$.

For $f=(P,Q)$ put $H=xP+yQ$, $K=xQ-yP$ and restrict them to the unit
circle to obtain $R$ and $\Omega$. Write $Z$ for the zeros of $\Omega$.
When $Z$ is empty, set $I=\int_0^{2\pi}\frac{R(\theta)}{\lvert\Omega(\theta)\rvert} \mathrm{d}\theta$.

| Question | With invariant rays | Without invariant rays | Lean proof |
| --- | --- | --- | --- |
| GAS | $R \lt 0$ on $Z$ | $I \lt 0$ | [`dense_gas_iff`](PlanarHgas/Criterion.lean) |
| Lyapunov stable | Some $C\ge 0$ satisfies $H\le C\lvert K\rvert$ everywhere on the unit circle | $I\le 0$ | [`dense_lyapunov_iff`](PlanarHgas/Lyapunov.lean) |
| Centre | Impossible | $I=0$ | [`dense_centre_iff`](PlanarHgas/Centre.lean) |

[Trajectory.lean](PlanarHgas/Trajectory.lean) defines the maximal forward
solution on the set of times attained by solution segments.
[Continuation.lean](PlanarHgas/Continuation.lean) proves that this set is
a half-line or an interval $[0,T)$, and that a bounded solution continues
for all forward time. GAS requires Lyapunov stability in Euclidean norm,
forward completeness and convergence to zero from every initial state.
`stable_iff_lyapunov` also proves the equivalence with the finite-segment
test in the max norm. A [centre](PlanarHgas/PeriodicOrbit.lean) is an
equilibrium with a punctured neighbourhood of nonstationary periodic orbits.
[CentreWinding](PlanarHgas/CentreWinding.lean) proves that every nonzero
initial point of such a homogeneous centre returns after one turn.
The angular lift is continuous and injective on that sweep and changes
by exactly $2\pi$ or $-2\pi$. Thus the orbits surround the origin.

### How the proof works

[Polar.lean](PlanarHgas/Polar.lean) constructs a real angle along a nonzero
solution. In physical time, the derivative of $\log r-F(\theta)$ is
$r^{d-1}(R-\Omega F')$. In the rotating case a bounded periodic potential
makes $R-\Omega F'$ constant. In the invariant-ray case
[Confinement.lean](PlanarHgas/Confinement.lean) bounds the angular excursion
by one turn. These estimates give the GAS criterion even for multiple zeros
of $\Omega$ and for $\Omega$ identically zero.

The necessity of the Lyapunov bound uses [analyticity](PlanarHgas/AnalyticRatio.lean).
If $\Omega$ vanishes to higher order than $R$ at $a$, then locally
$\lvert\Omega\rvert\le C\lvert\theta-a\rvert\lvert R\rvert$. Where $R \gt 0$, a bound on radial growth
bounds the change in $\log\lvert\theta-a\rvert$. A solution that starts sufficiently
close to the ray would stay in a compact region of angles with positive
radial rate, forcing it to [escape](PlanarHgas/Escape.lean).
[RayNecessity.lean](PlanarHgas/RayNecessity.lean) concludes that stability
forces $R\le 0$ near such a ray.

For $I=0$, [RotatingCentre.lean](PlanarHgas/RotatingCentre.lean) shows
that small nonzero solutions stay away from zero, complete a turn in finite
time and recover their starting radius. Uniqueness makes the return periodic.
Conversely, a centre excludes invariant rays and a nonzero average rate.

## What the algebraic reductions prove

For a rotating field, let $I$ denote the change in log radius over a turn
in the forward direction. For an integer polynomial pair $A,D$, write
$J=\int_{\mathbb R}\frac{A(t)}{D(t)}\mathrm{d}t$. A valid pair has no real root of
$D$ and has either $A=0$ or a degree gap of at least two. A valid algebraic
sum has rational weights and offset, and each [root label](PlanarHgas/Labels.lean)
gives an integer polynomial and a rational open interval with a unique
real root and no root at either endpoint.

| Input | Verified output |
| --- | --- |
| Rotating rational field | [An integer pair](PlanarHgas/TurnValues.lean) with $J=-I/2$. |
| Integer pair | [A rotating integer field](PlanarHgas/IntegerField.lean) of degree $\deg D+1$ with $I=-2J$. |
| Algebraic sum $E$ with defining degrees $d_j$ | [A valid pair](PlanarHgas/AlgSum.lean) with $J=-\pi E$ and $\deg D\le 2+\sum_j(2d_j+4)$. The corresponding [field](PlanarHgas/IntegerField.lean) is GAS iff $E \lt 0$, Lyapunov stable iff $E\le 0$, and a centre iff $E=0$. |
| Integer pair of denominator degree $n$ | [A sum](PlanarHgas/BoundedLabels.lean) with $J=-2\pi E$, at most $\lfloor n/2\rfloor$ unit-weight summands and one common square-free defining polynomial of degree at most $n^2$. |

Consequently [`turn_values`](PlanarHgas/TurnValues.lean) identifies the
possible values of $I/(2\pi)$ over rotating integer fields, allowing the
degree to vary, with all real algebraic numbers. The executable reductions
below give the corresponding algorithms on encoded inputs.

### From the integral to a sign test

[Partial fractions](PlanarHgas/PartialFractions.lean) handle arbitrary
multiplicities. [`residue_formula`](PlanarHgas/Residue.lean) proves
$J=2\pi i S=-2\pi\operatorname{Im} S$, where $S$ is the sum of the
upper-half-plane residues. We integrate on symmetric intervals before
taking the limit, since a single simple-pole term need not be absolutely
integrable. [Hermite reduction](PlanarHgas/HermiteInput.lean) preserves
the integral and does not increase the denominator degree.
[The local expansion](PlanarHgas/HermiteResidue.lean) also identifies the
preserved residues. The [degree bound](PlanarHgas/IntegralDegree.lean)
for $J/(2\pi)$ is $\binom{n}{\lfloor n/2\rfloor}$.

For the square-free representative, the following statements use the
paper's $n,\tau,\tau_1$ for the reduced degree and coefficient bounds.

1. [`Newton.prop_convergence`](PlanarHgas/ConvergenceSeparation.lean) and
   [`Newton.separation`](PlanarHgas/Separation.lean) justify the precision
   even at zero. [`Newton.steps_bound`](PlanarHgas/NewtonSize.lean) gives
   $k\le n(\tau+2n)+4n+3\tau+\tau_1+7$ and the same file proves
   $q\le 4n+\tau+\tau_1+1$.
2. [`Newton.newton_query`](PlanarHgas/NewtonQuery.lean) handles either
   orientation, with either sign of the integer denominator. It derives
   the error and separation estimates from the polynomial input.
   [`Newton.field_queries`](PlanarHgas/IntegralSlp.lean) uses one fraction
   for GAS, Lyapunov stability and centre recognition. Its program loads
   the resulting integers explicitly. They can have very large bit lengths.
3. [`Newton.approximation_circuit`](PlanarHgas/SlpApprox.lean) proves the
   existence of a rational circuit of polynomial size for the specified
   approximation. It starts with 1, [loads signed integers](PlanarHgas/SlpIntCost.lean)
   and [reuses the matrix](PlanarHgas/SlpMatrix.lean) at every step. Its
   cost includes the [generator matrices](PlanarHgas/SlpGenerators.lean)
   and [extraction of the imaginary part](PlanarHgas/QuotientOutput.lean).
4. [`Newton.bounded_queries`](PlanarHgas/SlpBound.lean) gives a polynomial
   bound `queryCost n τ τ₁` on each integer sign program. The
   [compiler](PlanarHgas/SlpCompile.lean) uses at most $4m+q+7$ integer
   gates for $m$ rational gates and the sign test.
   [`Newton.bounded_field_queries`](PlanarHgas/SlpBound.lean) applies the
   two tests to all three decisions on rotating rational fields.

The size proof uses [elimination with weighted rows](PlanarHgas/SlpFixedInverse.lean).
At column $j$ multiply each remaining equation by its coefficient of the
unknown $x_j$ and sum. The pivot is the sum of the squares of these
coefficients. Independence of the active columns makes it positive.
Every prescribed column order works. For an $r$ by $r$ matrix with
entries already available, one inverse entry costs at most
$5r^3+8r^2+5r$ additional gates. Here $r=2n$.
[FPPosSLP](PlanarHgas/FPPosSLP.lean) bounds the cost of generating the program.

### Executable maps on binary words

The following theorems in `PlanarHgas.BitWords` quantify over every
input word. For instance, `gasToProgram_spec w` states that the field
encoded by `w` is GAS if and only if the output of the integer program
encoded by `gasToProgram w` is positive. A malformed source word
maps to a rejecting instance. The next table covers correctness and
output size. The following section gives the computation time bounds.

| Transformation | Acceptance | Verified size information |
| --- | --- | --- |
| Signed square-root sum → ALGSUM | [`ssrToAlg_spec`](PlanarHgas/BitSsr.lean) | [`ssrToAlg_size`](PlanarHgas/BitSsrSize.lean) bounds output length by $\max(12,13L)$. |
| ALGSUM → INTSIGN | [`algToIntegral_spec`](PlanarHgas/BitAlgSum.lean) | [`algToIntegral_degree`](PlanarHgas/BitAlgSize.lean) bounds the degree and [`algToIntegral_length`](PlanarHgas/BitAlgLength.lean) bounds the binary length. |
| INTSIGN → ALGSUM | [`integralToAlg_spec`](PlanarHgas/BitReverse.lean) | [`integralTerms_valid`](PlanarHgas/IntegralTerms.lean) bounds the number of summands and [`integralToAlg_length`](PlanarHgas/BitReverseSize.lean) bounds the binary length. |
| HGAS₂ → INTSIGN | [`gasToIntegral_spec`](PlanarHgas/BitFields.lean) | [`gasToIntegral_length`](PlanarHgas/GasIntegralSize.lean) gives a quadratic output bound. |
| INTSIGN → HGAS₂ | [`integralToGas_spec`](PlanarHgas/BitReductions.lean) | [`integralToGas_length`](PlanarHgas/IntegralFieldSize.lean) gives a quadratic output bound. |
| INTSIGN → PosSLP | [`integralToProgram_spec`](PlanarHgas/BitReductions.lean) | [`integralToProgram_length`](PlanarHgas/IntegralProgramSize.lean) bounds the full binary listing in terms of the original word. |
| HGAS₂ → PosSLP | [`gasToProgram_spec`](PlanarHgas/BitReductions.lean) | [`gasToProgram_length`](PlanarHgas/BitReverse.lean) composes the two bounds. |
| HLS₂ → PosSLP | [`hlsToProgram_spec`](PlanarHgas/BitDynamics.lean) | [`hlsToProgram_length`](PlanarHgas/BitStabilitySize.lean) includes the last subtraction. |
| HLS₂ ↔ ALGSUM | [`hlsToAlg_spec`, `algToHls_spec`](PlanarHgas/BitStability.lean) | [Both lengths](PlanarHgas/BitStabilitySize.lean) include rejection and equality. |
| HGAS₂ and HLS₂ → existential real sentences | [`gasSentence_spec`, `hlsSentence_spec`](PlanarHgas/BitRealCertificate.lean) include complements. | [Gate equations](PlanarHgas/RealCertificate.lean) use one variable per register and one extra comparison. |

[BitWords](PlanarHgas/BitWords.lean) frames a block by prefixing each bit
with 1 and terminating the block with 0. A signed integer uses a sign bit
and a nonempty magnitude, least significant bit first. Unreduced rational
numbers, negative denominators and padded magnitudes are accepted. A
zero denominator is rejected. Univariate lists start with the constant
term. Empty lists and trailing zero coefficients are allowed. Field
inputs specify the degree followed by exactly $2d+2$ rational coefficients.
The [parser](PlanarHgas/BitFields.lean) checks the lengths before indexing.
The [program decoder](PlanarHgas/EmitBits.lean) rejects bad opcodes and
forward references.

[Sturm–Tarski queries](PlanarHgas/SturmTarski.lean) count distinct real
roots with prescribed signs, including multiple roots.
[Interval counts](PlanarHgas/SturmInterval.lean) exclude both endpoints.
[InputChecks](PlanarHgas/InputChecks.lean) validates polynomial pairs
and algebraic labels. [BisectLabel](PlanarHgas/BisectLabel.lean) keeps
the middle half on an exact midpoint hit. [SelectDisk](PlanarHgas/SelectDisk.lean)
excludes all other complex roots. [DenseAlgSum](PlanarHgas/DenseAlgSum.lean)
implements the forward Möbius construction.

The reverse computation uses [power sums](PlanarHgas/DenseResidues.lean)
and Newton identities to construct the polynomial of degree $n^2$.
[ResidueHeight](PlanarHgas/ResidueHeight.lean) bounds the coefficient sizes.
[Box subdivision](PlanarHgas/PoleBoxes.lean) with a
[Taylor test](PlanarHgas/TaylorTest.lean) approximates the poles.
[SubdivisionBounds](PlanarHgas/SubdivisionBounds.lean) bounds the number
of tests and the sizes of their coordinate arguments. [Cluster](PlanarHgas/Cluster.lean)
selects one point for each distinct pole. [SampleLabel](PlanarHgas/SampleLabel.lean)
checks the half-plane and interval at the computed precision.
[UpperTerms](PlanarHgas/UpperTerms.lean) keeps repeated residues.

The [Hermite algorithm](PlanarHgas/DenseHermite.lean) solves the reduction
equations by rational elimination. [DenseHermiteHeight](PlanarHgas/DenseHermiteHeight.lean)
bounds both output lists. [EliminationResources](PlanarHgas/EliminationResources.lean)
bounds the elimination steps, with a separate cost for applying the
polynomial operator. [EmitHermite](PlanarHgas/EmitHermite.lean)
uses those bounds for either orientation of the sign test. A separate
[ray test](PlanarHgas/RayAlgorithm.lean) decides the weak Lyapunov
inequality on four oriented charts using signs of successive derivatives.

The build runs [field and parser tests](PlanarHgas/ReductionTests.lean),
[algebraic input tests](PlanarHgas/BitAlgTests.lean) and
[residue label tests](PlanarHgas/ReverseTests.lean). These executable
checks supplement the proofs.

### Cost on binary inputs

[BitModel](PlanarHgas/BitModel.lean) defines a typed program with
binary scalars, pairs, lists and options. A primitive costs
$(1+u+v)^4$ for input and output widths $u,v$. This is a specified
charge for copying and elementary arithmetic. A branch charges only
the arm taken. A [fold](PlanarHgas/BitRecursion.lean) charges every
body invocation on its actual arguments. The predicate `FP` requires
a polynomial bound on both work and output width. [Iteration](PlanarHgas/FPIterate.lean)
requires bounds on all intermediate states. [Unary clocks](PlanarHgas/FPFuel.lean)
are constructed from the input without a new primitive.

The [stack machine](PlanarHgas/StackMachine.lean) charges for single-bit
operations. [Compilation](PlanarHgas/StackSimulation.lean) covers all
the typed programs, including [integer](PlanarHgas/StackInt.lean) and
[rational arithmetic](PlanarHgas/StackRat.lean) and normalization by
[gcd](PlanarHgas/StackGcd.lean). [Finite control](PlanarHgas/StackControl.lean)
preserves the step count and gives a fixed register bound.
The [reverse simulation](PlanarHgas/StackReverse.lean) yields
`Stack.Graph.polytime_iff`, `decides_iff` and `manyOne_iff` on raw binary
words. These are mathematical cost bounds. They give no timing estimates
for Lean's evaluator.

| Maps and tests | Checked cost proofs in `PlanarHgas.BitModel` |
| --- | --- |
| Signed square roots → ALGSUM → INTSIGN | [Signed inputs](PlanarHgas/FPSigned.lean), [label validation](PlanarHgas/FPDenseLabel.lean), [disk selection](PlanarHgas/FPAlgDisk.lean) and [algebraic sums](PlanarHgas/FPAlgReduction.lean). |
| INTSIGN ↔ HGAS₂ | [Forward](PlanarHgas/FPIntegral.lean), [reverse and equivalence in P](PlanarHgas/FPGas.lean). [Sturm tests](PlanarHgas/FPDenseSturm.lean) include the invariant-ray branch. |
| ALGSUM → HGAS₂ and QHGAS | [FPForward](PlanarHgas/FPForward.lean) includes any fixed odd coprime weights, by way of the rotating field. |
| Hermite reduction | [DenseRat.Binary.hermite_fp and hermite_binary](PlanarHgas/HermiteFP.lean) cover coefficient computation and binary output. |
| PosSLP generation | [Iteration counts](PlanarHgas/FPEmitNumbers.lean), [compilation and serialization](PlanarHgas/FPEmitCompile.lean) and [tests](PlanarHgas/FPTests.lean). [FPPosSLP](PlanarHgas/FPPosSLP.lean) includes the full generator from binary inputs. |
| INTSIGN → ALGSUM | [FPReverse](PlanarHgas/FPReverse.lean) includes power sums, subdivision and labelling. The program computes unreduced powers and proves agreement with the modular-power implementation. |
| Weighted GAS | [FPWeighted](PlanarHgas/FPWeighted.lean) handles binary weights, both parities, the axis cases and malformed inputs. |
| HLS₂ ↔ ALGSUM and exact equality | [FPTrace](PlanarHgas/FPTrace.lean) and [lattice reduction](PlanarHgas/FPLattice.lean) prove the two reductions and the polynomial cost of both the equality and centre decisions. |
| HLS₂ → PosSLP | [FPWeak](PlanarHgas/FPWeak.lean) includes [four ray charts](PlanarHgas/FPRayFaces.lean). |
| Existential real sentences | [FPReal](PlanarHgas/FPReal.lean) covers both HGAS₂ and HLS₂ and their complements. |
| Remark 7.7 | [FPConditional](PlanarHgas/FPConditional.lean) proves polynomial cost unconditionally. The sign decision needs the stated separation hypothesis. |

### The three counting levels

The theorem [`BitModel.counting_chain`](PlanarHgas/DClassification.lean)
proves the entire inclusion chain of Corollary 6.9. For a binary language
$L$, `TimeWith posSLP L` means a deterministic polynomial-time program
with a PosSLP oracle. `TimeAt 3 L` allows a deterministic polynomial-time
program with a single oracle three PP levels above P.
[DOracle](PlanarHgas/DOracle.lean) combines the oracles by tagging
queries. [SpaceOracle](PlanarHgas/SpaceOracle.lean) simulates every
finite level in polynomial space on the control graph. The space
bound covers all intermediate stacks.

[OracleClassification](PlanarHgas/OracleClassification.lean) transfers
the bound to [finite control with a query instruction](PlanarHgas/OracleStack.lean).
The machine submits one stack as a query and pushes the answer bit.
Its polynomial clock is independent of the answers. A deterministic
machine gives the number of random bits in unary. Each branch of the
majority test can ask adaptive queries at the preceding level.
[OracleEquivalence](PlanarHgas/OracleEquivalence.lean) proves the
converse simulation, level by level. Its `Stack.Ask.counting_chain`
states Corollary 6.9 for these machines. The theorem `Stack.Ask.turing_iff`
identifies their deterministic oracle reductions with those in Corollary 7.8.

1. [Signed sums](PlanarHgas/Gap.lean) and
   [threshold queries](PlanarHgas/DCount.lean) compute counts at the
   first level. A [logarithmic derivative identity](PlanarHgas/CHOrdered.lean)
   for Dirichlet convolution gives the [scaled prime indicator](PlanarHgas/CHPrimeGap.lean).
   [Möbius inversion](PlanarHgas/CHCycleCount.lean) tests the cycle
   condition. [DGenerator](PlanarHgas/DGenerator.lean) selects the
   first cycle, and [CHMass](PlanarHgas/CHMass.lean) counts the
   contributions needed for the product residue.
2. [DPortion](PlanarHgas/DPortion.lean) computes one term in the
   rounded sum. [DScore](PlanarHgas/DScore.lean) sums the terms at
   the second level.
3. [DFirst](PlanarHgas/DFirst.lean) finds the first successful test
   by counting successes in prefixes and using binary search.
   [DSign](PlanarHgas/DSign.lean) needs the third level for this
   search. It handles malformed programs by assigning output zero.
   [CountingTests](PlanarHgas/CountingTests.lean) includes the
   modulus two and a program with a negative output.

### The sign test and an independent hierarchy proof

The [counting proof](PlanarHgas/CHClassification.lean) starts from the
integer output of a division-free circuit. [CHModuli](PlanarHgas/CHModuli.lean)
bounds its size relative to a primorial. [CHResidues](PlanarHgas/CHResidues.lean)
uses a rounded sum of fractions to locate its residue.
[CHSign](PlanarHgas/CHSign.lean) recovers the sign at the first power of
two for which the rounded sum is far enough from both endpoints.
The test also rejects zero.

[CHLogic](PlanarHgas/CHLogic.lean) expresses this calculation as a fixed
formula on a large table. [FPTable](PlanarHgas/FPTable.lean) computes
its binary length and any requested bit in polynomial time.
[CHTranslate](PlanarHgas/CHTranslate.lean) turns the formula into a
finite tree of strict majority tests. [PPLevel](PlanarHgas/PPLevel.lean)
and [PPEmbed](PlanarHgas/PPEmbed.lean) combine the tests at each level
into queries to one lower-level language. In `BitModel.PP.MachineLevel`
a binary stack machine prints the number of independent coin flips in
unary. Each branch computes two queries and a final decision using
polynomial-time stack machines. [Regression tests](PlanarHgas/ClassificationTests.lean)
exercise the reader, signed modular evaluation, malformed programs,
query framing and square-root equality.

[Oracle](PlanarHgas/Oracle.lean) checks the implications of Corollary 7.8
for classes closed under many-one reductions, including NP. Its adaptive
oracle programs have polynomial clocks and polynomial bounds on state
size for every oracle. Under a polynomial separation bound, substituting
the decision algorithm for each HGAS₂ query puts the entire computation
in P. The proof gives arbitrarily small nonzero sums if the assumed
hardness holds for a class outside P. It constructs no such hard class.
[DWitness](PlanarHgas/DWitness.lean) also verifies the containment of
NP in P with a PP oracle. [ReportedBounds](PlanarHgas/ReportedBounds.lean)
proves the two implications in Remark 6.11 with the reported results
as explicit hypotheses. Neither hypothesis enters the counting proof.

### Equality of algebraic sums

For a rational linear combination $E$ of algebraic numbers $x_i$, take
a finite common extension $K$ of $\mathbb Q$. The [trace
criterion](PlanarHgas/TraceTest.lean) tests
$\operatorname{Tr}_{K/\mathbb Q}(E x_i^k)=0$ for each $i$ and
$0\le k \lt \deg(x_i)$. Under the embeddings of $K$ into the complex
numbers, interpolation expresses the conjugates of the images of each
$x_i$ as values of a polynomial in those images. The trace equalities
therefore force the sum of the squared absolute values of the images
of $E$ to vanish. This proves $E=0$.

The [row computation](PlanarHgas/TraceRows.lean) divides the traces by
$[K:\mathbb Q]$. It uses the mean of the roots of the minimal polynomial
of each product $x_j x_i^k$. [Product labels](PlanarHgas/ProductLabel.lean)
select these roots by bisection. [Lattice reduction](PlanarHgas/LatticeLoop.lean)
searches for short integer relations. With $n$ rows of squared length at
most $2^b$, the exchange budget is $3(bn^2+1)$. A [resultant lower
bound](PlanarHgas/MinpolyBounds.lean) makes the [acceptance
test](PlanarHgas/RelationTrial.lean) exact. The [first successful
degree](PlanarHgas/MinpolySearch.lean) is the minimal degree.
[Stored vectors](PlanarHgas/LatticeStored.lean) avoid recomputing
projections. The implementation needs no input factorization or supplied
relations.

The [product labels](PlanarHgas/ProductLabelSize.lean), [rounded
weights](PlanarHgas/RelationBisectSize.lean), [exchange
iterations](PlanarHgas/LatticeRunHeight.lean) and [Euclidean
remainders](PlanarHgas/DenseRemainderTrace.lean) have explicit polynomial
size estimates. [Equality tests](PlanarHgas/EqualityTests.lean) include
a repeated root, the equality $2\sqrt{2}=\sqrt{8}$, a centre, a stable
node, an unstable node and malformed inputs.

### Fixed-degree languages

[Real quantifier elimination](PlanarHgas/QEProjection.lean) proves that
one existential real quantifier preserves definability by a finite
tree of signs from the original ring of parameters. A [sampling
argument](PlanarHgas/SignSamples.lean) covers roots, intervals between
consecutive roots and both tails. [Sign determination](PlanarHgas/SignDetermination.lean)
recovers all joint sign patterns using bounded products in Sturm
queries. The proof permits the zero polynomial and arbitrary degree
drops. [Elimination in blocks](PlanarHgas/QEExtend.lean) also handles
finite complex vectors by separating their coordinates.

For each positive degree, [semialgebraic](PlanarHgas/Semialgebraic.lean)
gives a finite list of integer multivariate polynomials and a Boolean
function of their signs for each of the three decisions.
The proof combines [ray tests](PlanarHgas/QERay.lean), including the
uniform circle bound for Lyapunov stability, and [finite
witnesses](PlanarHgas/QEWitness.lean) for the rotating branch.
The result also applies to signed numerators and denominators and
rejects zero denominators.

[CircuitClassification](PlanarHgas/CircuitClassification.lean) proves
the following results for **nonuniform** polynomial-size constant-depth
families with the [fixed-width encoding](PlanarHgas/FixedField.lean).
All three languages belong to TC⁰. In every odd degree, GAS and centre
recognition are TC⁰-complete under AC⁰ oracle reductions and lie outside
AC⁰. The same classification holds for Lyapunov stability in every
positive degree. [Polynomial sign circuits](PlanarHgas/CircuitBinary.lean)
supply the upper bound. [Substitution](PlanarHgas/CircuitSubstitution.lean)
supplies hardness, including for [networks with shared gates](PlanarHgas/CircuitNetwork.lean).
The [majority lower bound](PlanarHgas/MajorityLower.lean) is proved
from scratch using approximation by low-degree functions over the field
of two elements.

[FOClassification](PlanarHgas/FOClassification.lean) proves the
corresponding upper bounds and hardness for [uniform schemas](PlanarHgas/FOUniform.lean)
using first-order formulas with order and BIT on tuples.
The schema fixes the wiring from the input length, with polynomial
size and constant depth. The three completeness theorems are
`Circuits.FO.gas_complete`, `hls_complete` and `centre_complete`.
[Direct connections](PlanarHgas/FODlog.lean) have a logarithmic
scan bound in a bit-serial model.
[DirectHardness](PlanarHgas/DirectHardness.lean) accepts arbitrary
polynomially bounded source graphs with a [clocked multitape
checker](PlanarHgas/DirectProgram.lean). The new checker uses bit
scans and calls to the source checker. The proof accounts for shared
gates and empty and repeated inputs. The four
`Circuits.FO.Relative` completeness results include
[fixed-weight GAS](PlanarHgas/CircuitQuasi.lean) for coprime odd
weights and even $n$ with $p+q+\delta=pqn$. These theorems use the specified
direct-connection conventions. [FOAddresses](PlanarHgas/FOAddresses.lean)
bounds the cost of rejecting oversized and invalid address tracks. The
length track is canonical. [FOEvaluation](PlanarHgas/FOEvaluation.lean)
proves polynomial-time evaluation of the uniform schemas on words.

### Source of the cubic proof

The [cubic obstruction](PlanarHgas/CubicObstruction.lean) adapts Jun Liu’s
Apache-2.0 Lean proof from
[j49liu/homogeneous-lyapunov-counterexample-lean](https://github.com/j49liu/homogeneous-lyapunov-counterexample-lean/tree/0e39542d3ec6a49b287df47ebeb85d129cf8b55c),
revision `0e39542d3ec6a49b287df47ebeb85d129cf8b55c`. The support modules
carry the source notices. [CubicObstructionBasic](PlanarHgas/CubicObstructionBasic.lean)
includes the licence. The bridge in this project proves that the cubic
field in Section 4 satisfies the theorem’s hypotheses.

## Theorem map

The table distinguishes correctness of mathematical constructions from
the cost of computing them. The names are relative to `PlanarHgas`.

| Paper | Lean declarations and scope |
| --- | --- |
| Section 2 | [Scaling](PlanarHgas/Scaling.lean) covers maximal lifetimes and local versus global attraction. [Weak comparisons](PlanarHgas/WeakSquareRoot.lean) reduce to strict signed square-root sum. |
| Section 1(B) | [LocalAttraction](PlanarHgas/LocalAttraction.lean) proves forward completeness from stability and the equivalence of centre and stable nonattraction in the rotating case. [CentreWinding](PlanarHgas/CentreWinding.lean) proves that every nonzero orbit at a homogeneous centre returns after a full turn. |
| Lemma 2.3 | [Landau and factor heights](PlanarHgas/FactorHeight.lean), [primitive square-free part](PlanarHgas/FactorHeightSquarefree.lean) and the [strict Mahler bound](PlanarHgas/MahlerSeparation.lean) and the [separation bound used here](PlanarHgas/ConvergenceSeparation.lean). |
| Theorem 3.1, Corollary 3.3 | [`gas_iff_polar_test`](PlanarHgas/Criterion.lean) covers continuously differentiable fields homogeneous under real scalings. [`dense_even_not_gas`](PlanarHgas/FixedDegree.lean) excludes positive even degree. |
| Section 3 | [AngularZeros](PlanarHgas/AngularZeros.lean) treats finiteness of the angular zero set in a period. |
| Lemma 3.2 | [UniformEstimate](PlanarHgas/UniformEstimate.lean) proves sufficiency of the uniform angular estimate, including existence of forward angular solutions. |
| Lemmas 4.1 and 6.1 | [`dense_tangent`](PlanarHgas/Chart.lean) proves the degree bounds, nonvanishing denominator, absolute integrability and substitution formula. [`ray_chart`, `dense_gas_iff_arithmetic`](PlanarHgas/Preprocessing.lean) include the vertical direction and the case of an identically zero angular polynomial. |
| Lemma 4.2 | [RationalResidueDegree](PlanarHgas/RationalResidueDegree.lean) proves the middle binomial bound on algebraic degree. |
| Lemmas 4.2 and 4.4, Proposition 4.5 | [`factor_certificate`](PlanarHgas/Factorization.lean) proves existence and uniqueness. [`dense_gas_iff_factor`](PlanarHgas/FactorChart.lean) gives the two branches before quantifier elimination. [`factor_tests`](PlanarHgas/FactorTests.lean) and `rotating_not_gas_factor` include equality and rejection. |
| Section 4 examples | [The two cubic families](PlanarHgas/Examples.lean) and their [explicit factor certificates](PlanarHgas/CubicCertificate.lean) and [principal parts](PlanarHgas/CubicResidue.lean) include the GAS cubic with $I=-2\pi$ and the periodic case $I=0$. [`lf_cubic_obstruction`](PlanarHgas/CubicObstruction.lean) proves the absence of local real-analytic and polynomial Lyapunov functions. |
| Proposition 4.5, Theorems 5.1 and 5.4 | [`semialgebraic`, `semialgebraic_fractions`](PlanarHgas/Semialgebraic.lean), [`gas_tc0`, `gas_classification`](PlanarHgas/CircuitClassification.lean). The upper bound and reductions use nonuniform circuits. |
| Theorems 5.4, 8.8 and 9.3, Corollary 9.5 | [DirectHardness](PlanarHgas/DirectHardness.lean) proves uniform hardness and membership in the direct-connection model. [MainResults](PlanarHgas/MainResults.lean) collects the classifications by parity. |
| Lemma 5.3, Theorem 5.4 | [`Counting.threshold`, `Counting.padded_majority`](PlanarHgas/Counting.lean), [bit positions](PlanarHgas/Digits.lean) and [`majority_gas`](PlanarHgas/FixedDegree.lean) prove the majority construction in every odd degree. |
| Theorem 5.4 and Section 9 | [`project_spec`](PlanarHgas/MajorityProjection.lean) and the [GAS](PlanarHgas/MajorityPosition.lean) and [weak stability and centre](PlanarHgas/ShiftedPosition.lean) output position formulas include empty words. |
| Lemmas 6.2–6.4 | [Hermite reduction](PlanarHgas/HermiteReduction.lean), [scalar iteration](PlanarHgas/Newton.lean), [quotient algebra](PlanarHgas/QuotientAlgebra.lean), [inverse existence](PlanarHgas/QuotientNewton.lean) and [Gaussian rationality](PlanarHgas/QuotientApprox.lean). |
| Proposition 6.5 through Theorem 6.8 | The sign test above includes the [rational multiplication matrix](PlanarHgas/QuotientMatrix.lean) of size $2n$, its nonzero determinant and the adjugate formula. The [integer program](PlanarHgas/SlpQuery.lean) appends exactly $q+7$ gates to the two registers for the fraction. |
| Lemmas 6.2 and 6.6 | [Proper inputs](PlanarHgas/SharpHermite.lean), the [discriminant multiplier](PlanarHgas/SharpSeparation.lean), [integer polynomial over all subsets](PlanarHgas/SubsetPolynomial.lean) and [lower bounds](PlanarHgas/SubsetSeparation.lean). |
| Proposition 6.5 and Theorems 6.7–6.8 | [Intermediate estimates and sign margins](PlanarHgas/SharpConvergence.lean), [minimum coefficient widths](PlanarHgas/ExactBits.lean) and a generator with these exact parameters. The standard emitter may use one extra bit. |
| Corollary 6.9 | [DClassification](PlanarHgas/DClassification.lean) proves the three-level inclusion chain, including polynomial space. [PPMachine](PlanarHgas/PPMachine.lean) gives a separate finite-level proof. |
| Proposition 6.10 | [`gasSentence_spec`, `gasSentence_size`](PlanarHgas/BitRealCertificate.lean) use real gate equations for both signs in place of the direct factor certificate. |
| Propositions 7.1 and 7.2 | [`ssr_direct_degree`, `ssr_direct`](PlanarHgas/SsrDirect.lean) prove exact degree $2m+1$, positive angular velocity, $I=2\pi E$ and GAS iff $E \lt 0$. [`ssr_polynomials`, `ssr_gas`](PlanarHgas/SsrPolynomial.lean) and [`ssr_integral_sign`](PlanarHgas/RationalIntegral.lean) prove the alternative route via the integral $-\pi E$. Both allow positive real radicands, repetitions and empty sums. |
| Propositions 7.1 and 7.2 | [DirectSsrField](PlanarHgas/DirectSsrField.lean) and [FPDirectSsr](PlanarHgas/FPDirectSsr.lean) verify the direct binary maps, preserving the exact degree in Proposition 7.1. |
| Section 7 examples | [Thresholds](PlanarHgas/ThresholdExamples.lean), [modular factorizations](PlanarHgas/QuinticFactors.lean), [disk isolation](PlanarHgas/QuinticDisk.lean), [coefficient scales](PlanarHgas/QuinticScales.lean) and [41-bit maximum](PlanarHgas/QuinticChart.lean). [`Quintic.exact_turn`, `Quintic.exact_gas`](PlanarHgas/QuinticField.lean) prove the turn and stability of the [degree-17 field](PlanarHgas/QuinticData.lean). [`Quintic.galEquivSymm`, `Quintic.not_by_radicals`](PlanarHgas/QuinticGal.lean) identify the Galois group with $S_5$ and exclude expression by radicals. |
| Theorem 7.6 | [Isolating disks](PlanarHgas/IsolatingDisk.lean), [the Möbius integral](PlanarHgas/MobiusIntegral.lean) and [`root_polynomials`](PlanarHgas/RootRealization.lean) give the forward map. For the reverse map, [`differences_rational`](PlanarHgas/ResiduePolynomial.lean) proves rationality of the monic double product. [`label_of_approx`](PlanarHgas/PolePrecisionInput.lean) checks the interval obtained from a sufficiently accurate pole approximation. |
| Example 7.9 | [Rounding](PlanarHgas/QuinticRounding.lean) checks the two numerical approximations. [QuinticAngle](PlanarHgas/QuinticAngle.lean) proves the sector estimate. [QuinticExact](PlanarHgas/QuinticExact.lean) proves the bit width and excludes expression by radicals for the normalized turn. |
| Remark 7.7(i,iii) | [Integer radicals](PlanarHgas/RootComparisons.lean), [singular values and multiplicities](PlanarHgas/SingularComparison.lean), and [compilation to indexed root gates](PlanarHgas/IndexedRoots.lean). |
| Remark 7.7(i) | [Integer roots with unary exponent](PlanarHgas/FPIntegerRoots.lean) and [singular values](PlanarHgas/FPSingularBits.lean) reduce to ALGSUM and HGAS₂ in polynomial time. The matrix proof computes the [characteristic polynomial](PlanarHgas/FPCharpoly.lean) and [positive roots](PlanarHgas/FPPositiveRoots.lean) with multiplicities. [Tests](PlanarHgas/FPComparisonTests.lean) include rectangular, zero and repeated singular values. |
| Corollary 7.8 | [Oracle reductions](PlanarHgas/Oracle.lean) and conditional consequences. |
| Remark 7.7(ii) | [`approxNegative_spec`](PlanarHgas/ConditionalSign.lean) verifies the conditional algorithm under the stated separation hypothesis. |
| Theorem 8.2 | [`exists_covering_turn`](PlanarHgas/QuasiTurn.lean) constructs a periodic parametrization of the weighted circle. [`polar_lift`](PlanarHgas/QuasiLift.lean), [gauge estimates](PlanarHgas/QuasiGauge.lean) and [`gas_iff_weighted_test`](PlanarHgas/QuasiCriterion.lean) give the GAS criterion in physical time. |
| Lemmas 8.3–8.4 and Propositions 8.5–8.6 | [Weights](PlanarHgas/QuasiResidues.lean), [the rotating form](PlanarHgas/QuasiReduction.lean), [the change of angle](PlanarHgas/QuasiIntegral.lean), [periodicity](PlanarHgas/QuasiPeriodic.lean) and [the two parity cases](PlanarHgas/QuasiDecisions.lean). |
| Lemma 8.7 and Theorem 8.8 | [Axis and slope tests](PlanarHgas/QuasiAxis.lean), [degree bounds](PlanarHgas/QuasiSize.lean), [`algsum_to_quasi`, `majority_quasi`](PlanarHgas/QuasiFamilies.lean) the [linear parts](PlanarHgas/QuasiJets.lean), the [nilpotent examples](PlanarHgas/QuasiExample.lean) and [the cubic pullback](PlanarHgas/QuasiCubic.lean). |
| Theorem 8.8 | [`quasiToGas_spec`, `gasToQuasi_spec`](PlanarHgas/BitQuasi.lean), [`algToType_spec`, `typeToAlg_spec`](PlanarHgas/BitQuasiOdd.lean) cover binary transformations including prescribed odd coprime weights. |
| Theorem 9.3 and Corollary 9.5 | [`hls_classification`, `centre_classification`](PlanarHgas/CircuitClassification.lean) prove completeness for nonuniform circuits and the AC⁰ exclusions. |
| Lemma 9.1 and Corollary 9.2 | [`algZero_spec`, `decideCentre_spec`](PlanarHgas/BitZero.lean) give unconditional equality and centre tests. |
| Lemma 9.1 | [`AlgSum.zero_iff_relation_system`](PlanarHgas/RootRelations.lean) proves correctness given a labelling and a spanning family of rational relations. Repeated labels and roots equal to 1 contribute to the same coordinate. |
| Theorem 7.6, Corollary 9.2, Theorem 9.3 | [`dense_rotating_tests`, `intsign_tests`](PlanarHgas/Arithmetic.lean) cover both directions between rotating fields and rational integrals over the reals. For the oriented integral $J=-I/2$, GAS means $J \gt 0$, Lyapunov stability means $J\ge 0$, and a centre means $J=0$. |
| Theorem 9.3, Remark 9.4 | [`Counting.shifted_blocks`](PlanarHgas/Widths.lean), [square bits](PlanarHgas/Squares.lean), [`majority_stability`, `majority_lyapunov`, `equilibriumLine_of_even_stable`](PlanarHgas/FixedDegree.lean) prove the reduction in every positive degree and the even-degree obstruction to isolation. |
| Corollary 9.5 | [`centre_family_iff`, `majority_centre`](PlanarHgas/CentreFamily.lean) prove the determinant test and the odd-degree construction. [`dense_even_not_centre`](PlanarHgas/Arithmetic.lean) excludes even degree. |
| Section 10 | [`Stack.Graph.reduces_nonzero_turn`](PlanarHgas/RotationPromise.lean) proves that any test correct on rotating fields with nonzero turn integral suffices for all four variable-degree problems. The reduction satisfies the promise on every word. |

In the three majority theorems the input is a nonempty bit string indexed
from 1 through $n$. A tie counts as a majority. The GAS construction
accepts a majority. The Lyapunov and centre constructions accept its
complement. Each theorem uses its own field. The degree in Lean is $2d+1$
for `majority_gas` and `majority_centre`, and $d+1$ for `majority_lyapunov`.

## Scope of verification

The proofs check the mathematical conclusions and cost bounds in the
stated models. The reduction algorithms sometimes differ from the
manuscript. For example, the executable root labelling uses power sums
and certified subdivision, the equality decision uses traces, and the
existential real sentences use the equations of an integer program.
The explicit quintic example is verified separately. The general disk
selector may refine the interval in that example.

The project does not verify the implementation of Lean, the speed of
compiled Lean code, or the literature survey. It uses the two reports
in Remark 6.11 only as hypotheses for conditional statements. Background
results about other models, such as the Blum–Shub–Smale characterization,
are not dependencies of these proofs. The questions in Section 10
remain open. The equivalences do not decide whether HGAS₂ belongs to P.
