import PlanarHgas

set_option format.width 1000

/-! Logical dependencies of the public theorems, grouped by module. -/

-- AlgDiskHeight.lean
#print axioms PlanarHgas.DenseRat.Height.Small.of_num
#print axioms PlanarHgas.DenseRat.Height.Small.of_sized
#print axioms PlanarHgas.DenseRat.Height.bisect
#print axioms PlanarHgas.DenseRat.Height.endpoints
#print axioms PlanarHgas.DenseRat.Height.term_bound

-- AlgHeight.lean
#print axioms PlanarHgas.DenseRat.Height.mass_nonneg
#print axioms PlanarHgas.DenseRat.Height.le_mass
#print axioms PlanarHgas.DenseRat.Height.Clears.cons
#print axioms PlanarHgas.DenseRat.Height.Clears.tail
#print axioms PlanarHgas.DenseRat.Height.Clears.add
#print axioms PlanarHgas.DenseRat.Height.Clears.scale
#print axioms PlanarHgas.DenseRat.Height.Clears.mul
#print axioms PlanarHgas.DenseRat.Height.Small.mono
#print axioms PlanarHgas.DenseRat.Height.Small.mul
#print axioms PlanarHgas.DenseRat.Height.Small.sub
#print axioms PlanarHgas.DenseRat.Height.Bound.mono
#print axioms PlanarHgas.DenseRat.Height.Bound.nil
#print axioms PlanarHgas.DenseRat.Height.Bound.add
#print axioms PlanarHgas.DenseRat.Height.Bound.neg
#print axioms PlanarHgas.DenseRat.Height.Bound.sub
#print axioms PlanarHgas.DenseRat.Height.Bound.mul
#print axioms PlanarHgas.DenseRat.Height.PairBound.mono
#print axioms PlanarHgas.DenseRat.Height.PairBound.weighted
#print axioms PlanarHgas.DenseRat.Height.pair_den
#print axioms PlanarHgas.DenseRat.Height.PairBound.combine
#print axioms PlanarHgas.DenseRat.Height.PairBound.plus
#print axioms PlanarHgas.DenseRat.Height.PairBound.times

-- AlgKernelHeight.lean
#print axioms PlanarHgas.DenseRat.Height.small_one
#print axioms PlanarHgas.DenseRat.Height.Bound.single
#print axioms PlanarHgas.DenseRat.Height.const_bound
#print axioms PlanarHgas.DenseRat.Height.offset_bound
#print axioms PlanarHgas.DenseRat.Height.linear_bound
#print axioms PlanarHgas.DenseRat.Height.PairBound.power
#print axioms PlanarHgas.DenseRat.Height.sumTo_bound
#print axioms PlanarHgas.DenseRat.Height.pull_bound
#print axioms PlanarHgas.DenseRat.Height.quotient_bound
#print axioms PlanarHgas.DenseRat.Height.kernelCost_mono
#print axioms PlanarHgas.DenseRat.Height.kernel_bound
#print axioms PlanarHgas.DenseRat.Height.rootCost_mono
#print axioms PlanarHgas.DenseRat.Height.root_bound

-- AlgSum.lean
#print axioms PlanarHgas.AlgSum.unique
#print axioms PlanarHgas.AlgSum.accepts_iff
#print axioms PlanarHgas.IntegralInput.gap
#print axioms PlanarHgas.RootLabel.realizedWithin
#print axioms PlanarHgas.AlgSum.realizedWithin
#print axioms PlanarHgas.algsum_to_bounded_integral
#print axioms PlanarHgas.algsum_to_integral
#print axioms PlanarHgas.integral_to_algsum

-- AlgebraicFractions.lean
#print axioms PlanarHgas.algebraic_fractions

-- AlgebraicIntegral.lean
#print axioms PlanarHgas.algebraic_im
#print axioms PlanarHgas.integral_algebraic_sum
#print axioms PlanarHgas.realized_iff_algebraic

-- AlgebraicPoles.lean
#print axioms PlanarHgas.Newton.AlgebraicPoles.map_poly
#print axioms PlanarHgas.Newton.AlgebraicPoles.map_poles
#print axioms PlanarHgas.Newton.AlgebraicPoles.map_eval
#print axioms PlanarHgas.Newton.AlgebraicPoles.map_scale
#print axioms PlanarHgas.Newton.AlgebraicPoles.map_residues
#print axioms PlanarHgas.Newton.AlgebraicPoles.map_residue

-- AnalyticRatio.lean
#print axioms PlanarHgas.analytic_ratio

-- AngularZeros.lean
#print axioms PlanarHgas.angular_zeros_finite
#print axioms PlanarHgas.angular_zeros_one_turn

-- ApproxSize.lean
#print axioms PlanarHgas.DenseRat.Height.Small.sized
#print axioms PlanarHgas.DenseRat.coarse_le
#print axioms PlanarHgas.DenseRat.approxBits_mono
#print axioms PlanarHgas.DenseRat.bisect_size
#print axioms PlanarHgas.DenseRat.approx_size

-- Arctan.lean
#print axioms PlanarHgas.integral_periodic_arctan

-- Arithmetic.lean
#print axioms PlanarHgas.dense_even_ray
#print axioms PlanarHgas.dense_even_not_centre
#print axioms PlanarHgas.rotating_tests
#print axioms PlanarHgas.dense_rotating_tests
#print axioms PlanarHgas.intsign_tests

-- Attraction.lean
#print axioms PlanarHgas.Segment.shift
#print axioms PlanarHgas.lyapunov_of_bound
#print axioms PlanarHgas.attraction_of_rate

-- BisectLabel.lean
#print axioms PlanarHgas.DenseRat.halveLabel_width
#print axioms PlanarHgas.DenseRat.bisectLabel_width
#print axioms PlanarHgas.DenseRat.halveLabel_spec
#print axioms PlanarHgas.DenseRat.bisectLabel_spec

-- BitAlgHeight.lean
#print axioms PlanarHgas.BitWords.readRat_bound
#print axioms PlanarHgas.BitWords.readSummand_bound
#print axioms PlanarHgas.BitWords.readAlg_bound

-- BitAlgLength.lean
#print axioms PlanarHgas.BitWords.integerPair_size
#print axioms PlanarHgas.BitWords.algToIntegral_length
#print axioms PlanarHgas.BitWords.algIntegralCost_mono
#print axioms PlanarHgas.BitWords.algToGas_length
#print axioms PlanarHgas.BitWords.algToProgram_length
#print axioms PlanarHgas.BitWords.ssrToIntegral_length
#print axioms PlanarHgas.BitWords.ssrToGas_length
#print axioms PlanarHgas.BitWords.ssrToProgram_length

-- BitAlgSize.lean
#print axioms PlanarHgas.BitWords.readSummand_size
#print axioms PlanarHgas.BitWords.readAlg_size
#print axioms PlanarHgas.BitWords.algToIntegral_degree

-- BitAlgSum.lean
#print axioms PlanarHgas.BitWords.readSummand_summandBits
#print axioms PlanarHgas.BitWords.readAlg_algBits
#print axioms PlanarHgas.BitWords.algsum_algBits
#print axioms PlanarHgas.BitWords.selectorSpec
#print axioms PlanarHgas.BitWords.selectedIntegral_spec
#print axioms PlanarHgas.BitWords.algToIntegral_spec
#print axioms PlanarHgas.BitWords.algToIntegral_valid
#print axioms PlanarHgas.BitWords.algToGas_spec
#print axioms PlanarHgas.BitWords.algToProgram_spec

-- BitClassification.lean
#print axioms PlanarHgas.BitModel.equivalences
#print axioms PlanarHgas.BitModel.polynomial_time_equivalences
#print axioms PlanarHgas.BitModel.sign_bounds

-- BitDynamics.lean
#print axioms PlanarHgas.BitWords.rotation_none
#print axioms PlanarHgas.BitWords.rotation_some
#print axioms PlanarHgas.BitWords.no_centre_of_none
#print axioms PlanarHgas.BitWords.nonpositive_spec
#print axioms PlanarHgas.BitWords.weakProgram_spec
#print axioms PlanarHgas.BitWords.stabilityProgram_spec
#print axioms PlanarHgas.BitWords.hlsToProgram_spec

-- BitFields.lean
#print axioms PlanarHgas.BitWords.splitField_ofFn
#print axioms PlanarHgas.BitWords.readField_fieldBits
#print axioms PlanarHgas.BitWords.readPair_pairBits
#print axioms PlanarHgas.BitWords.readField_size
#print axioms PlanarHgas.BitWords.intsign_pairBits
#print axioms PlanarHgas.BitWords.hgas_fieldBits
#print axioms PlanarHgas.BitWords.gasToIntegral_spec

-- BitModel.lean
#print axioms PlanarHgas.BitModel.bits_pair
#print axioms PlanarHgas.BitModel.bits_some
#print axioms PlanarHgas.BitModel.bits_none
#print axioms PlanarHgas.BitModel.bits_nil
#print axioms PlanarHgas.BitModel.bits_cons
#print axioms PlanarHgas.BitModel.bits_append
#print axioms PlanarHgas.BitModel.length_le
#print axioms PlanarHgas.BitModel.bits_mem
#print axioms PlanarHgas.BitModel.bits_word

-- BitNumbers.lean
#print axioms PlanarHgas.BitWords.readInt_intWord
#print axioms PlanarHgas.BitWords.length_intWord
#print axioms PlanarHgas.BitWords.magnitude_append_zero
#print axioms PlanarHgas.BitWords.magnitude_bound
#print axioms PlanarHgas.BitWords.readInt_size
#print axioms PlanarHgas.BitWords.readRat_spec
#print axioms PlanarHgas.BitWords.readRat_words
#print axioms PlanarHgas.BitWords.readInts_intBlocks
#print axioms PlanarHgas.BitWords.readRats_ratBlocks
#print axioms PlanarHgas.BitWords.readRats_length

-- BitPrograms.lean
#print axioms PlanarHgas.BitModel.poly_mono
#print axioms PlanarHgas.BitModel.FP.basic
#print axioms PlanarHgas.BitModel.FP.id
#print axioms PlanarHgas.BitModel.FP.const
#print axioms PlanarHgas.BitModel.FP.congr
#print axioms PlanarHgas.BitModel.FP.comp
#print axioms PlanarHgas.BitModel.FP.pair
#print axioms PlanarHgas.BitModel.FP.fst
#print axioms PlanarHgas.BitModel.FP.snd
#print axioms PlanarHgas.BitModel.FP.cond
#print axioms PlanarHgas.BitModel.FP.option
#print axioms PlanarHgas.BitModel.FP.some
#print axioms PlanarHgas.BitModel.FP.uncons
#print axioms PlanarHgas.BitModel.FP.cons

-- BitQuasi.lean
#print axioms PlanarHgas.BitWords.readQuasi_quasiBits
#print axioms PlanarHgas.BitWords.qhgas_quasiBits
#print axioms PlanarHgas.BitWords.evenQuasi_spec
#print axioms PlanarHgas.BitWords.answerField_spec
#print axioms PlanarHgas.BitWords.weightedToGas_spec
#print axioms PlanarHgas.BitWords.quasiToGas_spec
#print axioms PlanarHgas.BitWords.quasiToIntegral_spec
#print axioms PlanarHgas.BitWords.quasiToProgram_spec
#print axioms PlanarHgas.BitWords.unitType_valid
#print axioms PlanarHgas.BitWords.coeff_reverse
#print axioms PlanarHgas.BitWords.unitType_spec
#print axioms PlanarHgas.BitWords.gasToQuasi_spec

-- BitQuasiOdd.lean
#print axioms PlanarHgas.BitWords.quasiToAlg_spec
#print axioms PlanarHgas.BitWords.typeToAlg_spec
#print axioms PlanarHgas.BitWords.inflate_degree
#print axioms PlanarHgas.BitWords.inflate_valid
#print axioms PlanarHgas.BitWords.inflate_spec
#print axioms PlanarHgas.BitWords.gasToType_rotating
#print axioms PlanarHgas.BitWords.integralToType_spec
#print axioms PlanarHgas.BitWords.algToType_spec
#print axioms PlanarHgas.BitWords.ssrToType_spec
#print axioms PlanarHgas.BitWords.algToQuasi_spec

-- BitQuasiSize.lean
#print axioms PlanarHgas.BitWords.readQuasi_bounds
#print axioms PlanarHgas.BitWords.readQuasi_degrees
#print axioms PlanarHgas.BitWords.quasiToGas_length
#print axioms PlanarHgas.BitWords.quasiToIntegral_length
#print axioms PlanarHgas.BitWords.quasiToAlg_length
#print axioms PlanarHgas.BitWords.typeToAlg_length
#print axioms PlanarHgas.BitWords.quasiToProgram_length
#print axioms PlanarHgas.BitWords.weightedCost_mono
#print axioms PlanarHgas.BitWords.gasToQuasi_length
#print axioms PlanarHgas.BitWords.gasToType_length
#print axioms PlanarHgas.BitWords.integralToType_length
#print axioms PlanarHgas.BitWords.algToType_length
#print axioms PlanarHgas.BitWords.ssrToType_length
#print axioms PlanarHgas.BitWords.algToQuasi_length
#print axioms PlanarHgas.BitWords.readQuasi_chartBits

-- BitRealCertificate.lean
#print axioms PlanarHgas.RealCertificate.parse_bits
#print axioms PlanarHgas.RealCertificate.encode_length
#print axioms PlanarHgas.RealCertificate.encode_spec
#print axioms PlanarHgas.RealCertificate.gasSentence_spec
#print axioms PlanarHgas.RealCertificate.gasSentence_length
#print axioms PlanarHgas.RealCertificate.gasSentence_size
#print axioms PlanarHgas.RealCertificate.hlsSentence_spec
#print axioms PlanarHgas.RealCertificate.hlsSentence_length

-- BitRecursion.lean
#print axioms PlanarHgas.BitModel.bits_suffix
#print axioms PlanarHgas.BitModel.fold_cost_bound
#print axioms PlanarHgas.BitModel.FP.reduce
#print axioms PlanarHgas.BitModel.FP.foldr
#print axioms PlanarHgas.BitModel.FP.append
#print axioms PlanarHgas.BitModel.FP.output
#print axioms PlanarHgas.BitModel.bits_map_le
#print axioms PlanarHgas.BitModel.FP.map
#print axioms PlanarHgas.BitModel.FP.bind
#print axioms PlanarHgas.BitModel.FP.mapOption
#print axioms PlanarHgas.BitModel.FP.zipOption
#print axioms PlanarHgas.BitModel.FP.mapM

-- BitReductions.lean
#print axioms PlanarHgas.BitWords.integralToGas_spec
#print axioms PlanarHgas.BitWords.zeroProgram_reject
#print axioms PlanarHgas.BitWords.signProgram_spec
#print axioms PlanarHgas.BitWords.integralToProgram_spec
#print axioms PlanarHgas.BitWords.gasToProgram_spec

-- BitReverse.lean
#print axioms PlanarHgas.BitWords.integralToAlg_spec
#print axioms PlanarHgas.BitWords.gasToAlg_spec
#print axioms PlanarHgas.BitWords.gasToProgram_length

-- BitReverseSize.lean
#print axioms PlanarHgas.BitWords.residueTermCost_mono
#print axioms PlanarHgas.BitWords.residueTerm_length
#print axioms PlanarHgas.BitWords.simpleTerms_length
#print axioms PlanarHgas.BitWords.reverseCost_mono
#print axioms PlanarHgas.BitWords.integralTerms_length
#print axioms PlanarHgas.BitWords.integralToAlg_length
#print axioms PlanarHgas.BitWords.gasToAlg_length

-- BitSsr.lean
#print axioms PlanarHgas.BitWords.readSsrTerms_ssrBlocks
#print axioms PlanarHgas.BitWords.readSsr_ssrBits
#print axioms PlanarHgas.BitWords.positiveRadicands_iff
#print axioms PlanarHgas.BitWords.ssr_ssrBits
#print axioms PlanarHgas.BitWords.sqrtLabel_represents
#print axioms PlanarHgas.BitWords.sqrtSummands_value
#print axioms PlanarHgas.BitWords.zeroAlg_reject
#print axioms PlanarHgas.BitWords.ssrToAlg_valid
#print axioms PlanarHgas.BitWords.ssrToAlg_spec
#print axioms PlanarHgas.BitWords.ssrToIntegral_spec
#print axioms PlanarHgas.BitWords.ssrToGas_spec
#print axioms PlanarHgas.BitWords.ssrToProgram_spec

-- BitSsrSize.lean
#print axioms PlanarHgas.BitWords.length_pack_cons
#print axioms PlanarHgas.BitWords.length_algBits_integer
#print axioms PlanarHgas.BitWords.length_sqrtSummand
#print axioms PlanarHgas.BitWords.readSsr_size
#print axioms PlanarHgas.BitWords.ssrToAlg_size
#print axioms PlanarHgas.BitWords.sqrt_degreeBound
#print axioms PlanarHgas.BitWords.ssrIntegral_degree

-- BitStability.lean
#print axioms PlanarHgas.BitWords.stabilitySum_spec
#print axioms PlanarHgas.BitWords.hlsToAlg_spec
#print axioms PlanarHgas.BitWords.hls_fieldBits
#print axioms PlanarHgas.BitWords.algToGas_weak
#print axioms PlanarHgas.BitWords.unstable_reject
#print axioms PlanarHgas.BitWords.algToHls_spec

-- BitStabilitySize.lean
#print axioms PlanarHgas.BitWords.rotation_listBits
#print axioms PlanarHgas.BitWords.hlsToAlg_length
#print axioms PlanarHgas.BitWords.algToGas_reencode
#print axioms PlanarHgas.BitWords.algToHls_length
#print axioms PlanarHgas.BitWords.weakProgram_length
#print axioms PlanarHgas.BitWords.hlsToProgram_length

-- BitWords.lean
#print axioms PlanarHgas.BitWords.unpack_pack
#print axioms PlanarHgas.BitWords.pack_unpack
#print axioms PlanarHgas.BitWords.length_frame
#print axioms PlanarHgas.BitWords.length_pack
#print axioms PlanarHgas.BitWords.length_natWord
#print axioms PlanarHgas.BitWords.magnitude_natWord
#print axioms PlanarHgas.BitWords.readNat_natWord

-- BitZero.lean
#print axioms PlanarHgas.BitWords.algZero_spec
#print axioms PlanarHgas.BitWords.integralZero_spec
#print axioms PlanarHgas.BitWords.fieldCentre_spec
#print axioms PlanarHgas.BitWords.decideCentre_spec

-- BooleanApprox.lean
#print axioms PlanarHgas.Circuits.Lower.bit_not
#print axioms PlanarHgas.Circuits.Lower.length_word
#print axioms PlanarHgas.Circuits.Lower.bits
#print axioms PlanarHgas.Circuits.Lower.all_spec
#print axioms PlanarHgas.Circuits.Lower.any_spec
#print axioms PlanarHgas.Circuits.Lower.approximate

-- BooleanDegree.lean
#print axioms PlanarHgas.Circuits.Lower.Low.one
#print axioms PlanarHgas.Circuits.Lower.Low.weaken
#print axioms PlanarHgas.Circuits.Lower.Low.mul
#print axioms PlanarHgas.Circuits.Lower.Low.sum
#print axioms PlanarHgas.Circuits.Lower.bit_cases
#print axioms PlanarHgas.Circuits.Lower.Low.scale
#print axioms PlanarHgas.Circuits.Lower.Low.flip
#print axioms PlanarHgas.Circuits.Lower.Low.reflect
#print axioms PlanarHgas.Circuits.Lower.Low.sum_zero
#print axioms PlanarHgas.Circuits.Lower.Low.vanish

-- BooleanHalve.lean
#print axioms PlanarHgas.Circuits.Lower.missed_add
#print axioms PlanarHgas.Circuits.Lower.halve
#print axioms PlanarHgas.Circuits.Lower.amplify

-- BoundedLabels.lean
#print axioms PlanarHgas.integral_to_bounded_algsum

-- CHClassification.lean
#print axioms PlanarHgas.BitModel.hgas_CH
#print axioms PlanarHgas.BitModel.hls_CH
#print axioms PlanarHgas.BitModel.qhgas_CH
#print axioms PlanarHgas.BitModel.intsign_CH
#print axioms PlanarHgas.BitModel.algsum_CH
#print axioms PlanarHgas.BitModel.ssr_CH
#print axioms PlanarHgas.BitModel.centre_CH
#print axioms PlanarHgas.BitModel.type_CH

-- CHCycleCount.lean
#print axioms PlanarHgas.CHR.cycle_two
#print axioms PlanarHgas.CHR.cycle_order
#print axioms PlanarHgas.CHR.cycleCount_eq

-- CHCycleGap.lean
#print axioms PlanarHgas.CHR.cycleTest_fp
#print axioms PlanarHgas.CHR.cycleCount_gap
#print axioms PlanarHgas.CHR.cycle_gap_of_prime_gap
#print axioms PlanarHgas.CHR.cycle_gap

-- CHDecoder.lean
#print axioms PlanarHgas.CHR.lookup_power
#print axioms PlanarHgas.CHR.tableCycle_iff
#print axioms PlanarHgas.CHR.tableMass_eq
#print axioms PlanarHgas.CHR.cofactor
#print axioms PlanarHgas.CHR.enabled_iff
#print axioms PlanarHgas.CHR.value_eq
#print axioms PlanarHgas.CHR.accepts_table

-- CHHierarchy.lean
#print axioms PlanarHgas.BitModel.CH.congr
#print axioms PlanarHgas.BitModel.CH.or
#print axioms PlanarHgas.BitModel.CH.lt
#print axioms PlanarHgas.BitModel.CH.eq
#print axioms PlanarHgas.BitModel.CH.preimage
#print axioms PlanarHgas.BitModel.Reduces.inCH
#print axioms PlanarHgas.BitModel.votes_le
#print axioms PlanarHgas.BitModel.votes_cut
#print axioms PlanarHgas.BitModel.pad_count
#print axioms PlanarHgas.BitModel.CH.threshold
#print axioms PlanarHgas.BitModel.CH.exists_le
#print axioms PlanarHgas.BitModel.CH.word_majority

-- CHLogic.lean
#print axioms PlanarHgas.CHR.cycle_def
#print axioms PlanarHgas.CHR.hits_def
#print axioms PlanarHgas.CHR.mass_def
#print axioms PlanarHgas.CHR.enabled_def
#print axioms PlanarHgas.CHR.row_def
#print axioms PlanarHgas.CHR.value_def
#print axioms PlanarHgas.CHR.decoder_def
#print axioms PlanarHgas.CHR.decoder_uniform
#print axioms PlanarHgas.CHR.decoder_direct

-- CHMass.lean
#print axioms PlanarHgas.CHR.mass_gap
#print axioms PlanarHgas.CHR.mass_one

-- CHModuli.lean
#print axioms PlanarHgas.CHR.cutoff_eq
#print axioms PlanarHgas.CHR.cutoff_pos
#print axioms PlanarHgas.CHR.primes_count
#print axioms PlanarHgas.CHR.prod_primes
#print axioms PlanarHgas.CHR.modulus_bits
#print axioms PlanarHgas.CHR.modulus_lower
#print axioms PlanarHgas.CHR.register_bound
#print axioms PlanarHgas.CHR.output_bound
#print axioms PlanarHgas.CHR.residues_spec
#print axioms PlanarHgas.CHR.residue_spec
#print axioms PlanarHgas.CHR.residues_bound

-- CHOrdered.lean
#print axioms PlanarHgas.CHR.ordered_zero
#print axioms PlanarHgas.CHR.ordered_succ
#print axioms PlanarHgas.CHR.ordered_eq_zero
#print axioms PlanarHgas.CHR.ordered_moebius
#print axioms PlanarHgas.CHR.ordered_log
#print axioms PlanarHgas.CHR.ordered_prime

-- CHOrderedCount.lean
#print axioms PlanarHgas.CHR.digitProduct_succ
#print axioms PlanarHgas.CHR.ordered_count
#print axioms PlanarHgas.BitModel.FP.npow
#print axioms PlanarHgas.BitModel.FP.factorDigit
#print axioms PlanarHgas.BitModel.FP.digitProduct

-- CHOrderedGap.lean
#print axioms PlanarHgas.BitModel.ordered_gap
#print axioms PlanarHgas.BitModel.minusOnePow_fp
#print axioms PlanarHgas.BitModel.moebius_gap

-- CHPerfectPower.lean
#print axioms PlanarHgas.BitModel.Powers.step_fp
#print axioms PlanarHgas.BitModel.Powers.search_fp
#print axioms PlanarHgas.BitModel.Powers.candidate_fp
#print axioms PlanarHgas.BitModel.Powers.test_fp
#print axioms PlanarHgas.BitModel.Powers.test_spec
#print axioms PlanarHgas.BitModel.perfectPower_fp

-- CHPrimeGap.lean
#print axioms PlanarHgas.BitModel.prime_gap

-- CHProduct.lean
#print axioms PlanarHgas.CHR.cycle_exists
#print axioms PlanarHgas.CHR.hits_le
#print axioms PlanarHgas.CHR.mass_le
#print axioms PlanarHgas.CHR.product_residue

-- CHResidues.lean
#print axioms PlanarHgas.CHR.other_mul
#print axioms PlanarHgas.CHR.other_coprime
#print axioms PlanarHgas.CHR.weight_lt
#print axioms PlanarHgas.CHR.weight_spec
#print axioms PlanarHgas.CHR.weight_iff
#print axioms PlanarHgas.CHR.reconstruction_spec
#print axioms PlanarHgas.CHR.portion_bound
#print axioms PlanarHgas.CHR.tally_bound
#print axioms PlanarHgas.CHR.score_spec

-- CHSign.lean
#print axioms PlanarHgas.CHR.away_spec
#print axioms PlanarHgas.CHR.firstTest_spec
#print axioms PlanarHgas.CHR.firstTest_program

-- CHTable.lean
#print axioms PlanarHgas.CHR.squares_spec
#print axioms PlanarHgas.CHR.squares_bound
#print axioms PlanarHgas.CHR.table_length
#print axioms PlanarHgas.CHR.radix_bound
#print axioms PlanarHgas.CHR.table_bound
#print axioms PlanarHgas.CHR.table_get
#print axioms PlanarHgas.CHR.radix_large
#print axioms PlanarHgas.CHR.lookup_table

-- CHTranslate.lean
#print axioms PlanarHgas.CHR.posSLP_iff
#print axioms PlanarHgas.CHR.Succinct.up
#print axioms PlanarHgas.CHR.Succinct.term
#print axioms PlanarHgas.CHR.Succinct.translate
#print axioms PlanarHgas.CHR.succinct_CH
#print axioms PlanarHgas.CHR.posSLP_of_reader

-- Centre.lean
#print axioms PlanarHgas.centre_iff
#print axioms PlanarHgas.dense_centre_iff
#print axioms PlanarHgas.rotating_stability

-- CentreFamily.lean
#print axioms PlanarHgas.centre_family_iff
#print axioms PlanarHgas.majority_centre

-- CentreRay.lean
#print axioms PlanarHgas.centre_no_ray

-- CentreWinding.lean
#print axioms PlanarHgas.centre_surrounds
#print axioms PlanarHgas.dense_centre_surrounds

-- Chart.lean
#print axioms PlanarHgas.dense_tangent
#print axioms PlanarHgas.gas_iff_chart_integral

-- ChartPolynomial.lean
#print axioms PlanarHgas.chartPoly_eval
#print axioms PlanarHgas.polyA_eval
#print axioms PlanarHgas.polyB_eval
#print axioms PlanarHgas.polyD_eval
#print axioms PlanarHgas.chartPoly_natDegree_le
#print axioms PlanarHgas.polyA_natDegree_le
#print axioms PlanarHgas.chartPoly_coeff_top
#print axioms PlanarHgas.polyB_coeff_top
#print axioms PlanarHgas.polyB_natDegree
#print axioms PlanarHgas.polyD_natDegree

-- CircuitBinary.lean
#print axioms PlanarHgas.Circuits.binary_expanded
#print axioms PlanarHgas.Circuits.binary_positive
#print axioms PlanarHgas.Circuits.binary_tc0
#print axioms PlanarHgas.Circuits.regular_integer
#print axioms PlanarHgas.Circuits.regular_coefficients
#print axioms PlanarHgas.Circuits.decoded_tc0

-- CircuitBlock.lean
#print axioms PlanarHgas.Circuits.Arithmetic.sign_test

-- CircuitCarry.lean
#print axioms PlanarHgas.Circuits.Arithmetic.carry_test

-- CircuitClassification.lean
#print axioms PlanarHgas.Circuits.fixed_tc0
#print axioms PlanarHgas.Circuits.gas_tc0
#print axioms PlanarHgas.Circuits.hls_tc0
#print axioms PlanarHgas.Circuits.centre_tc0
#print axioms PlanarHgas.Circuits.gas_classification
#print axioms PlanarHgas.Circuits.hls_classification
#print axioms PlanarHgas.Circuits.centre_classification

-- CircuitDisc.lean
#print axioms PlanarHgas.Circuits.TC0.congr
#print axioms PlanarHgas.Circuits.TC0.length
#print axioms PlanarHgas.Circuits.TC0.const
#print axioms PlanarHgas.Circuits.TC0.not
#print axioms PlanarHgas.Circuits.TC0.and
#print axioms PlanarHgas.Circuits.TC0.or
#print axioms PlanarHgas.Circuits.TC0.ite
#print axioms PlanarHgas.Circuits.TC0.all
#print axioms PlanarHgas.Circuits.disc_tc0

-- CircuitExpansion.lean
#print axioms PlanarHgas.Circuits.Arithmetic.total_nil
#print axioms PlanarHgas.Circuits.Arithmetic.total_cons
#print axioms PlanarHgas.Circuits.Arithmetic.total_append
#print axioms PlanarHgas.Circuits.Arithmetic.total_flip
#print axioms PlanarHgas.Circuits.Arithmetic.Atom.mul_value
#print axioms PlanarHgas.Circuits.Arithmetic.total_times
#print axioms PlanarHgas.Circuits.Arithmetic.Budget.flip
#print axioms PlanarHgas.Circuits.Arithmetic.Budget.append
#print axioms PlanarHgas.Circuits.Arithmetic.Budget.times
#print axioms PlanarHgas.Circuits.Arithmetic.Expanded.zero
#print axioms PlanarHgas.Circuits.Arithmetic.Expanded.one
#print axioms PlanarHgas.Circuits.Arithmetic.Expanded.neg
#print axioms PlanarHgas.Circuits.Arithmetic.Expanded.add
#print axioms PlanarHgas.Circuits.Arithmetic.Expanded.mul
#print axioms PlanarHgas.Circuits.Arithmetic.Expanded.positive

-- CircuitHardness.lean
#print axioms PlanarHgas.Circuits.gasBit_source
#print axioms PlanarHgas.Circuits.gasBit_one
#print axioms PlanarHgas.Circuits.ShiftedMap.probe_bit
#print axioms PlanarHgas.Circuits.ShiftedMap.term_enabled
#print axioms PlanarHgas.Circuits.ShiftedMap.bit_fits
#print axioms PlanarHgas.Circuits.ShiftedMap.bit_eval
#print axioms PlanarHgas.Circuits.gas_hard
#print axioms PlanarHgas.Circuits.hls_hard
#print axioms PlanarHgas.Circuits.centre_hard
#print axioms PlanarHgas.Circuits.gas_lower
#print axioms PlanarHgas.Circuits.hls_lower
#print axioms PlanarHgas.Circuits.centre_lower
#print axioms PlanarHgas.Circuits.TC0Hard.network

-- CircuitMagnitude.lean
#print axioms PlanarHgas.Circuits.Arithmetic.expanded_magnitude
#print axioms PlanarHgas.Circuits.Arithmetic.expanded_bit
#print axioms PlanarHgas.Circuits.Arithmetic.expanded_integer

-- CircuitNetwork.lean
#print axioms PlanarHgas.Circuits.Network.size_le
#print axioms PlanarHgas.Circuits.Network.expand_value
#print axioms PlanarHgas.Circuits.Network.expand_fits
#print axioms PlanarHgas.Circuits.Network.computes
#print axioms PlanarHgas.Circuits.Network.realize
#print axioms PlanarHgas.Circuits.Network.decides_iff

-- CircuitPadding.lean
#print axioms PlanarHgas.Circuits.Padding.slots_length
#print axioms PlanarHgas.Circuits.Padding.slots_at
#print axioms PlanarHgas.Circuits.Padding.count_slots
#print axioms PlanarHgas.Circuits.Padding.majority_slots
#print axioms PlanarHgas.Circuits.Padding.gate_eval
#print axioms PlanarHgas.Circuits.Padding.gate_fits
#print axioms PlanarHgas.Circuits.Padding.address_space
#print axioms PlanarHgas.Circuits.Padding.oracle_gate_eval
#print axioms PlanarHgas.Circuits.Padding.oracle_gate_fits

-- CircuitQuasi.lean
#print axioms PlanarHgas.Circuits.qhgas_tc0
#print axioms PlanarHgas.Circuits.qhgas_classification

-- CircuitSubstitution.lean
#print axioms PlanarHgas.Circuits.eval_at
#print axioms PlanarHgas.Circuits.eval_replace
#print axioms PlanarHgas.Circuits.Fits.replace
#print axioms PlanarHgas.Circuits.simulate
#print axioms PlanarHgas.Circuits.BitMap.compose
#print axioms PlanarHgas.Circuits.BitMap.ask_fits
#print axioms PlanarHgas.Circuits.BitMap.ask_eval
#print axioms PlanarHgas.Circuits.BitMap.transfer
#print axioms PlanarHgas.Circuits.BitMap.hard
#print axioms PlanarHgas.Circuits.BitMap.lower

-- CircuitTest.lean
#print axioms PlanarHgas.Circuits.Arithmetic.pair_fits
#print axioms PlanarHgas.Circuits.Arithmetic.Test.mono
#print axioms PlanarHgas.Circuits.Arithmetic.Test.congr
#print axioms PlanarHgas.Circuits.Arithmetic.Test.const
#print axioms PlanarHgas.Circuits.Arithmetic.Test.not
#print axioms PlanarHgas.Circuits.Arithmetic.Test.and
#print axioms PlanarHgas.Circuits.Arithmetic.Test.or
#print axioms PlanarHgas.Circuits.Arithmetic.Test.ex
#print axioms PlanarHgas.Circuits.Arithmetic.Test.all
#print axioms PlanarHgas.Circuits.Arithmetic.Test.intEx
#print axioms PlanarHgas.Circuits.Arithmetic.Small.eq
#print axioms PlanarHgas.Circuits.Arithmetic.Small.table

-- CircuitWeighted.lean
#print axioms PlanarHgas.Circuits.Arithmetic.weighted_small

-- ClearHeight.lean
#print axioms PlanarHgas.DenseRat.SlotBounds.common_le
#print axioms PlanarHgas.DenseRat.SlotBounds.clear_bits
#print axioms PlanarHgas.DenseRat.clearPair_bits
#print axioms PlanarHgas.DenseRat.slotBounds_of_scaled

-- ClearLists.lean
#print axioms PlanarHgas.DenseRat.common_pos
#print axioms PlanarHgas.DenseRat.dvd_common
#print axioms PlanarHgas.DenseRat.clear_coeff
#print axioms PlanarHgas.DenseRat.clear_eq
#print axioms PlanarHgas.DenseRat.clearPair_eq
#print axioms PlanarHgas.DenseRat.clearPair_value
#print axioms PlanarHgas.DenseRat.clearPair_valid

-- Cluster.lean
#print axioms PlanarHgas.Subdivision.close_iff
#print axioms PlanarHgas.Subdivision.cluster_subset
#print axioms PlanarHgas.Subdivision.cluster_cover
#print axioms PlanarHgas.Subdivision.cluster_spaced
#print axioms PlanarHgas.Subdivision.cluster_equiv

-- ConditionalSign.lean
#print axioms PlanarHgas.BitWords.estimate_error
#print axioms PlanarHgas.BitWords.approxNegative_spec
#print axioms PlanarHgas.BitWords.conditional_gas
#print axioms PlanarHgas.BitWords.conditional_hls
#print axioms PlanarHgas.BitWords.estimate_size
#print axioms PlanarHgas.BitWords.not_separated

-- Confinement.lean
#print axioms PlanarHgas.angle_constant_at_zero
#print axioms PlanarHgas.angular_confinement_period
#print axioms PlanarHgas.ray_potential_period
#print axioms PlanarHgas.angular_confinement
#print axioms PlanarHgas.ray_potential

-- ConjugateBound.lean
#print axioms PlanarHgas.conjugate_degree
#print axioms PlanarHgas.conjugate_lower_bound

-- ConstantDepth.lean
#print axioms PlanarHgas.Circuits.Fits.mono
#print axioms PlanarHgas.Circuits.Fits.nodes_le
#print axioms PlanarHgas.Circuits.eval_plug
#print axioms PlanarHgas.Circuits.Fits.plug
#print axioms PlanarHgas.Circuits.poly_mono
#print axioms PlanarHgas.Circuits.Computes.size
#print axioms PlanarHgas.Circuits.input_word
#print axioms PlanarHgas.Circuits.oracle_self

-- Continuation.lean
#print axioms PlanarHgas.lifetime_extend
#print axioms PlanarHgas.trajectory_deriv
#print axioms PlanarHgas.lifetime_dichotomy
#print axioms PlanarHgas.lifetime_of_bounded

-- Convergence.lean
#print axioms PlanarHgas.Newton.size_bound
#print axioms PlanarHgas.Newton.contraction
#print axioms PlanarHgas.Newton.scalar_error
#print axioms PlanarHgas.Newton.error_sum
#print axioms PlanarHgas.Newton.convergence
#print axioms PlanarHgas.Newton.precision

-- ConvergencePolynomial.lean
#print axioms PlanarHgas.Newton.root_size
#print axioms PlanarHgas.Newton.derivative_at_root
#print axioms PlanarHgas.Newton.residue_bound
#print axioms PlanarHgas.Newton.coeff_bits
#print axioms PlanarHgas.Newton.coeff_size
#print axioms PlanarHgas.Newton.poles_card
#print axioms PlanarHgas.Newton.poles_conj
#print axioms PlanarHgas.Newton.poles_nonreal
#print axioms PlanarHgas.Newton.polynomial_convergence

-- ConvergenceSeparation.lean
#print axioms PlanarHgas.Newton.root_separation
#print axioms PlanarHgas.Newton.prop_convergence

-- ConvergenceVandermonde.lean
#print axioms PlanarHgas.Newton.det_gap
#print axioms PlanarHgas.Newton.det_sq

-- Counting.lean
#print axioms PlanarHgas.Counting.sigma_strictMono
#print axioms PlanarHgas.Counting.e_pos
#print axioms PlanarHgas.Counting.decomposition
#print axioms PlanarHgas.Counting.position_unique
#print axioms PlanarHgas.Counting.low_lt
#print axioms PlanarHgas.Counting.threshold
#print axioms PlanarHgas.Counting.majority_trace_det
#print axioms PlanarHgas.Counting.padded_majority
#print axioms PlanarHgas.Counting.a_even
#print axioms PlanarHgas.Counting.b_odd
#print axioms PlanarHgas.Counting.determinant

-- Criterion.lean
#print axioms PlanarHgas.gas_of_polar_test
#print axioms PlanarHgas.gas_iff_polar_test
#print axioms PlanarHgas.dense_gas_iff

-- CubicCertificate.lean
#print axioms PlanarHgas.CubicCertificate.parameter_chart
#print axioms PlanarHgas.CubicCertificate.lf_chart
#print axioms PlanarHgas.CubicCertificate.upper
#print axioms PlanarHgas.CubicCertificate.denominator
#print axioms PlanarHgas.CubicCertificate.triple
#print axioms PlanarHgas.CubicCertificate.numerator
#print axioms PlanarHgas.CubicCertificate.numerator_degree
#print axioms PlanarHgas.CubicCertificate.top
#print axioms PlanarHgas.CubicCertificate.repeated_root_example
#print axioms PlanarHgas.CubicCertificate.lf_example

-- CubicObstruction.lean
#print axioms PlanarHgas.lf_cubic_no_analytic
#print axioms PlanarHgas.lf_cubic_no_polynomial
#print axioms PlanarHgas.lf_cubic_obstruction

-- CubicObstructionActualFourierDegree.lean
#print axioms PlanarHgas.CubicObstruction.circleTrace_evenFourierExpansion
#print axioms PlanarHgas.CubicObstruction.halfAngleTrace_finiteFourierExpansion
#print axioms PlanarHgas.CubicObstruction.halfAngleFourierCoefficient_eq_paperFourierCoeff
#print axioms PlanarHgas.CubicObstruction.halfAngleFourierCoefficient_conj_symm
#print axioms PlanarHgas.CubicObstruction.manuscriptHalfAngleFourierDegree_le
#print axioms PlanarHgas.CubicObstruction.halfAnglePolynomial_natDegree_eq_center_add_actualDegree
#print axioms PlanarHgas.CubicObstruction.halfAngleFourierCoefficient_support
#print axioms PlanarHgas.CubicObstruction.halfAngleFourierCoefficient_top_ne_zero
#print axioms PlanarHgas.CubicObstruction.halfAngleFourierCoefficient_bottom_ne_zero
#print axioms PlanarHgas.CubicObstruction.manuscriptClearedPolynomial_coeff
#print axioms PlanarHgas.CubicObstruction.manuscriptClearedPolynomial_natDegree
#print axioms PlanarHgas.CubicObstruction.manuscriptClearedPolynomial_coeff_zero_ne
#print axioms PlanarHgas.CubicObstruction.halfAnglePolynomial_eq_X_pow_mul_manuscriptClearedPolynomial
#print axioms PlanarHgas.CubicObstruction.manuscriptClearedPolynomial_laurent_representation
#print axioms PlanarHgas.CubicObstruction.manuscriptClearedPolynomial_conjReflect
#print axioms PlanarHgas.CubicObstruction.halfAngleTrace_eq_const_of_manuscriptDegree_eq_zero
#print axioms PlanarHgas.CubicObstruction.circleTrace_eq_const_of_manuscriptDegree_eq_zero
#print axioms PlanarHgas.CubicObstruction.circleTraceDerivative_eq_zero_of_manuscriptDegree_eq_zero
#print axioms PlanarHgas.CubicObstruction.normalizedCircleTraceDerivative_eq_zero_of_manuscriptDegree_eq_zero
#print axioms PlanarHgas.CubicObstruction.manuscriptHalfAngleFactorization_of_degree_pos

-- CubicObstructionAnalyticLeadingTerm.lean
#print axioms PlanarHgas.CubicObstruction.sum_coordinateVector
#print axioms PlanarHgas.CubicObstruction.evalAt_diagonalPolynomial
#print axioms PlanarHgas.CubicObstruction.diagonalPolynomial_isHomogeneous
#print axioms PlanarHgas.CubicObstruction.diagonalPolynomial_ne_zero
#print axioms PlanarHgas.CubicObstruction.truncateFPowerSeries_apply_of_lt
#print axioms PlanarHgas.CubicObstruction.truncateFPowerSeries_apply_of_le
#print axioms PlanarHgas.CubicObstruction.truncateFPowerSeries_finite
#print axioms PlanarHgas.CubicObstruction.truncateFPowerSeries_partialSum
#print axioms PlanarHgas.CubicObstruction.truncateFPowerSeries_sum
#print axioms PlanarHgas.CubicObstruction.truncateFPowerSeries_hasFPowerSeriesOnBall
#print axioms PlanarHgas.CubicObstruction.derivSeries_truncate_eq_of_lt
#print axioms PlanarHgas.CubicObstruction.derivSeries_partialSum_truncate
#print axioms PlanarHgas.CubicObstruction.fderiv_partialSum_succ
#print axioms PlanarHgas.CubicObstruction.partialSum_succ_eq_diagonal
#print axioms PlanarHgas.CubicObstruction.partialSum_succ_eq_evalAt_diagonalPolynomial
#print axioms PlanarHgas.CubicObstruction.derivSeries_partialSum_eq_fderiv_diagonalPolynomial
#print axioms PlanarHgas.CubicObstruction.diagonal_apply_smul
#print axioms PlanarHgas.CubicObstruction.exists_diagonalCoefficientNonzero
#print axioms PlanarHgas.CubicObstruction.not_eventuallyEq_zero_of_punctured_pos
#print axioms PlanarHgas.CubicObstruction.leadingTaylorDegree_nonzero
#print axioms PlanarHgas.CubicObstruction.leadingTaylorDegree_prior
#print axioms PlanarHgas.CubicObstruction.leadingTaylorDegree_pos
#print axioms PlanarHgas.CubicObstruction.isLittleO_along_smul_of_isBigO_norm_pow_succ
#print axioms PlanarHgas.CubicObstruction.leadingTerm_ray_tendsto
#print axioms PlanarHgas.CubicObstruction.leadingTerm_nonnegative_of_local_pos
#print axioms PlanarHgas.CubicObstruction.fderiv_sub_leadingTerm_isBigO
#print axioms PlanarHgas.CubicObstruction.isBigO_along_smul_of_isBigO_norm_pow
#print axioms PlanarHgas.CubicObstruction.lieRemainder_isLittleO
#print axioms PlanarHgas.CubicObstruction.leadingLie_ray_tendsto
#print axioms PlanarHgas.CubicObstruction.leadingTerm_lieNonpositive_of_local_lie
#print axioms PlanarHgas.CubicObstruction.exists_leadingHomogeneousPolynomial

-- CubicObstructionBasic.lean
#print axioms PlanarHgas.CubicObstruction.evalAt_X₀
#print axioms PlanarHgas.CubicObstruction.evalAt_X₁
#print axioms PlanarHgas.CubicObstruction.evalAt_field₁
#print axioms PlanarHgas.CubicObstruction.evalAt_field₂
#print axioms PlanarHgas.CubicObstruction.radial_field_identity
#print axioms PlanarHgas.CubicObstruction.angular_field_identity
#print axioms PlanarHgas.CubicObstruction.field₁_isHomogeneous
#print axioms PlanarHgas.CubicObstruction.field₂_isHomogeneous
#print axioms PlanarHgas.CubicObstruction.vectorField_isHomogeneous
#print axioms PlanarHgas.CubicObstruction.eval_hasDerivAt
#print axioms PlanarHgas.CubicObstruction.circlePoint_zero
#print axioms PlanarHgas.CubicObstruction.circlePoint_one
#print axioms PlanarHgas.CubicObstruction.circleTrace_hasDerivAt
#print axioms PlanarHgas.CubicObstruction.circleTrace_differentiable
#print axioms PlanarHgas.CubicObstruction.circlePoint_ne_zero
#print axioms PlanarHgas.CubicObstruction.PositiveDefinite.circleTrace_pos
#print axioms PlanarHgas.CubicObstruction.circlePoint_periodic
#print axioms PlanarHgas.CubicObstruction.circleTrace_periodic
#print axioms PlanarHgas.CubicObstruction.circleTrace_continuous
#print axioms PlanarHgas.CubicObstruction.circleTraceDerivative_eq
#print axioms PlanarHgas.CubicObstruction.circleTraceDerivative_continuous
#print axioms PlanarHgas.CubicObstruction.circleTraceDerivative_periodic
#print axioms PlanarHgas.CubicObstruction.euler_eval
#print axioms PlanarHgas.CubicObstruction.radial_field_on_circle
#print axioms PlanarHgas.CubicObstruction.angular_field_on_circle
#print axioms PlanarHgas.CubicObstruction.field₁_on_circle
#print axioms PlanarHgas.CubicObstruction.field₂_on_circle
#print axioms PlanarHgas.CubicObstruction.evalAt_lieDerivative
#print axioms PlanarHgas.CubicObstruction.evalAt_lieDerivative_zero
#print axioms PlanarHgas.CubicObstruction.lieNonpositive_iff_awayFromZero
#print axioms PlanarHgas.CubicObstruction.lieDerivative_isHomogeneous
#print axioms PlanarHgas.CubicObstruction.lieDerivative_on_circle

-- CubicObstructionDegree.lean
#print axioms PlanarHgas.CubicObstruction.evalAt_smul_of_isHomogeneous
#print axioms PlanarHgas.CubicObstruction.lieDerivative_polar
#print axioms PlanarHgas.CubicObstruction.evalAt_neg_of_isHomogeneous
#print axioms PlanarHgas.CubicObstruction.circlePoint_add_pi
#print axioms PlanarHgas.CubicObstruction.circleTrace_pi_periodic_of_evenDegree
#print axioms PlanarHgas.CubicObstruction.PositiveDefinite.ne_zero
#print axioms PlanarHgas.CubicObstruction.positive_degree_of_positiveDefinite
#print axioms PlanarHgas.CubicObstruction.even_degree_of_positiveDefinite
#print axioms PlanarHgas.CubicObstruction.exists_positive_even_homogeneous_degree

-- CubicObstructionFejerRiesz.lean
#print axioms PlanarHgas.CubicObstruction.reflect_prod_X_sub_C
#print axioms PlanarHgas.CubicObstruction.reflect_eq_C_mul_prod_inv_roots
#print axioms PlanarHgas.CubicObstruction.roots_reflect
#print axioms PlanarHgas.CubicObstruction.roots_conjReflect
#print axioms PlanarHgas.CubicObstruction.reciprocalConj_zero
#print axioms PlanarHgas.CubicObstruction.reciprocalConj_reciprocalConj
#print axioms PlanarHgas.CubicObstruction.reciprocalConj_injective
#print axioms PlanarHgas.CubicObstruction.norm_reciprocalConj
#print axioms PlanarHgas.CubicObstruction.selfInversive_root_partition
#print axioms PlanarHgas.CubicObstruction.no_unit_roots_of_positive_laurent_representation
#print axioms PlanarHgas.CubicObstruction.StrictFejerRieszData.spectralFactor_natDegree
#print axioms PlanarHgas.CubicObstruction.StrictFejerRieszData.spectralFactor_ne_zero_closedDisk
#print axioms PlanarHgas.CubicObstruction.StrictFejerRieszData.spectralFactor_factorization

-- CubicObstructionFourierArgument.lean
#print axioms PlanarHgas.CubicObstruction.fourierContradiction_of_log_bound_awayFromZero
#print axioms PlanarHgas.CubicObstruction.fourierContradiction_of_log_bound
#print axioms PlanarHgas.CubicObstruction.no_positiveDefinite_homogeneous_polynomial_awayFromZero
#print axioms PlanarHgas.CubicObstruction.no_positiveDefinite_homogeneous_polynomial
#print axioms PlanarHgas.CubicObstruction.mainTheorem_item3_awayFromZero
#print axioms PlanarHgas.CubicObstruction.mainTheorem_item3
#print axioms PlanarHgas.CubicObstruction.mainTheorem_item3_allPoints

-- CubicObstructionFourierBasic.lean
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_eq_integral
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_derivative
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_derivative
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_comp_two
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_comp_two
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_zero
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_zero_re
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_const_mul
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_const_mul
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_add
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_add
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_finset_sum
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_sub
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_sub
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_coe_addCircle
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_fourier
#print axioms PlanarHgas.CubicObstruction.exp_int_mul_I_eq_fourier
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_one
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_one_zero
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_one_two
#print axioms PlanarHgas.CubicObstruction.ofReal_cos_two_eq_fourier
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_cos_two
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_cos_two_zero
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_cos_two_two
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_logDerivative_zero
#print axioms PlanarHgas.CubicObstruction.realPaperFourierCoeff_const_mul_logDerivative_zero
#print axioms PlanarHgas.CubicObstruction.norm_realPaperFourierCoeff_le_average
#print axioms PlanarHgas.CubicObstruction.norm_realPaperFourierCoeff_le_zero_re

-- CubicObstructionHalfAnglePolynomial.lean
#print axioms PlanarHgas.CubicObstruction.halfAngleTrace_two_mul
#print axioms PlanarHgas.CubicObstruction.halfAngleTraceDerivative_two_mul
#print axioms PlanarHgas.CubicObstruction.two_mul_halfAngleTraceDerivative_two_mul
#print axioms PlanarHgas.CubicObstruction.halfAngleTrace_hasDerivAt
#print axioms PlanarHgas.CubicObstruction.halfAngleTrace_continuous
#print axioms PlanarHgas.CubicObstruction.halfAngleTraceDerivative_continuous
#print axioms PlanarHgas.CubicObstruction.PositiveDefinite.halfAngleTrace_pos
#print axioms PlanarHgas.CubicObstruction.halfAngleTrace_periodic
#print axioms PlanarHgas.CubicObstruction.halfAngleTraceDerivative_periodic
#print axioms PlanarHgas.CubicObstruction.halfAnglePolynomial_eval_exp
#print axioms PlanarHgas.CubicObstruction.halfAnglePolynomial_laurent_representation
#print axioms PlanarHgas.CubicObstruction.halfAnglePolynomial_ne_zero_of_positiveDefinite
#print axioms PlanarHgas.CubicObstruction.halfAnglePolynomial_natDegree_le

-- CubicObstructionLeadingTermPositivity.lean
#print axioms PlanarHgas.CubicObstruction.exists_ne_zero_smul_circlePoint
#print axioms PlanarHgas.CubicObstruction.homogeneous_eq_zero_of_circleTrace_eq_zero
#print axioms PlanarHgas.CubicObstruction.leadingIntegratingExponent_hasDerivAt
#print axioms PlanarHgas.CubicObstruction.integral_radialCoefficient_eq_exponent_sub
#print axioms PlanarHgas.CubicObstruction.leadingIntegratingTransform_hasDerivAt
#print axioms PlanarHgas.CubicObstruction.circleTrace_eq_zero_of_angular_inequality_of_exists_zero
#print axioms PlanarHgas.CubicObstruction.positiveDefinite_of_nonnegative_of_lieNonpositive

-- CubicObstructionLocal.lean
#print axioms PlanarHgas.CubicObstruction.no_localAnalyticLyapunov

-- CubicObstructionLocalAnalyticCalculus.lean
#print axioms PlanarHgas.CubicObstruction.radiusSquared_nonneg
#print axioms PlanarHgas.CubicObstruction.radiusSquared_eq_zero_iff
#print axioms PlanarHgas.CubicObstruction.radiusSquared_pos
#print axioms PlanarHgas.CubicObstruction.euclideanNorm_zero
#print axioms PlanarHgas.CubicObstruction.euclideanNorm_nonneg
#print axioms PlanarHgas.CubicObstruction.euclideanNorm_pos
#print axioms PlanarHgas.CubicObstruction.euclideanNorm_pos_iff
#print axioms PlanarHgas.CubicObstruction.euclideanNorm_continuous
#print axioms PlanarHgas.CubicObstruction.fieldValue_smul
#print axioms PlanarHgas.CubicObstruction.fderiv_evalAt_apply
#print axioms PlanarHgas.CubicObstruction.functionLieDerivative_evalAt

-- CubicObstructionLogBound.lean
#print axioms PlanarHgas.CubicObstruction.logarithmicSecondHarmonicBound

-- CubicObstructionLogSeries.lean
#print axioms PlanarHgas.CubicObstruction.positiveLogSeries_hasSum
#print axioms PlanarHgas.CubicObstruction.negativeLogSeries_hasSum
#print axioms PlanarHgas.CubicObstruction.positiveLogSeries_hasSumUniformly
#print axioms PlanarHgas.CubicObstruction.negativeLogSeries_hasSumUniformly
#print axioms PlanarHgas.CubicObstruction.positiveLogDerivativeSeries_hasSumUniformly
#print axioms PlanarHgas.CubicObstruction.negativeLogDerivativeSeries_hasSumUniformly
#print axioms PlanarHgas.CubicObstruction.positiveLogSeries_hasDerivAt
#print axioms PlanarHgas.CubicObstruction.negativeLogSeries_hasDerivAt
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_positiveLogDerivativeSeries_two
#print axioms PlanarHgas.CubicObstruction.paperFourierCoeff_negativeLogDerivativeSeries_two
#print axioms PlanarHgas.CubicObstruction.manuscriptG_eq_factor_log_expansion
#print axioms PlanarHgas.CubicObstruction.manuscriptG_hasDerivAt
#print axioms PlanarHgas.CubicObstruction.manuscriptG_hasDerivAt_factor_log_series
#print axioms PlanarHgas.CubicObstruction.manuscript_logarithmic_fourier_formula

-- CubicObstructionStrictTrigonometricFactorization.lean
#print axioms PlanarHgas.CubicObstruction.manuscriptB_natDegree
#print axioms PlanarHgas.CubicObstruction.manuscriptB_monic
#print axioms PlanarHgas.CubicObstruction.manuscriptB_ne_zero
#print axioms PlanarHgas.CubicObstruction.manuscriptB_roots
#print axioms PlanarHgas.CubicObstruction.manuscriptB_coeff_zero_ne
#print axioms PlanarHgas.CubicObstruction.manuscriptBsharp_ne_zero
#print axioms PlanarHgas.CubicObstruction.manuscriptBsharp_natDegree
#print axioms PlanarHgas.CubicObstruction.manuscriptBsharp_roots
#print axioms PlanarHgas.CubicObstruction.manuscriptBsharp_eval_unit
#print axioms PlanarHgas.CubicObstruction.manuscript_exists_kappa_mul_B_Bsharp
#print axioms PlanarHgas.CubicObstruction.manuscript_laurent_eval_eq_kappa_norm_sq
#print axioms PlanarHgas.CubicObstruction.manuscriptB_eval_ne_closedDisk
#print axioms PlanarHgas.CubicObstruction.manuscript_normalize_strict_trigonometric_factor
#print axioms PlanarHgas.CubicObstruction.manuscript_strictFejerRiesz_of_selfInversive
#print axioms PlanarHgas.CubicObstruction.manuscript_strict_trigonometric_factorization

-- CubicResidue.lean
#print axioms PlanarHgas.CubicCertificate.lf_forms
#print axioms PlanarHgas.CubicCertificate.parameter_forms
#print axioms PlanarHgas.CubicCertificate.lf_rates
#print axioms PlanarHgas.CubicCertificate.parameter_rates
#print axioms PlanarHgas.CubicCertificate.lf_numerator
#print axioms PlanarHgas.CubicCertificate.upper_poles
#print axioms PlanarHgas.CubicCertificate.residue_at_i
#print axioms PlanarHgas.CubicCertificate.lf_residue
#print axioms PlanarHgas.CubicCertificate.lf_principal_part

-- DArithmetic.lean
#print axioms PlanarHgas.BitModel.powMod_fp
#print axioms PlanarHgas.BitModel.DTime.output
#print axioms PlanarHgas.BitModel.DTime.promote

-- DClassification.lean
#print axioms PlanarHgas.BitModel.Reduces.timeWith
#print axioms PlanarHgas.BitModel.TimeWith.simulate
#print axioms PlanarHgas.BitModel.TimeAt.counting
#print axioms PlanarHgas.BitModel.CountingHierarchy.pspace
#print axioms PlanarHgas.BitModel.posSLP_three
#print axioms PlanarHgas.BitModel.counting_chain
#print axioms PlanarHgas.BitModel.hgas_three
#print axioms PlanarHgas.BitModel.intsign_three
#print axioms PlanarHgas.BitModel.algsum_three
#print axioms PlanarHgas.BitModel.ssr_three
#print axioms PlanarHgas.BitModel.qhgas_three
#print axioms PlanarHgas.BitModel.hls_three

-- DCount.lean
#print axioms PlanarHgas.BitModel.DTime.threshold
#print axioms PlanarHgas.BitModel.DTime.count
#print axioms PlanarHgas.BitModel.DTime.bigSum
#print axioms PlanarHgas.BitModel.Gap.level_one

-- DFirst.lean
#print axioms PlanarHgas.BitModel.least_spec
#print axioms PlanarHgas.BitModel.least_le
#print axioms PlanarHgas.BitModel.least_le_of
#print axioms PlanarHgas.BitModel.lt_least
#print axioms PlanarHgas.BitModel.DTime.first
#print axioms PlanarHgas.BitModel.Gap.first

-- DGenerator.lean
#print axioms PlanarHgas.CHR.generator_one
#print axioms PlanarHgas.CHR.generator_spec
#print axioms PlanarHgas.CHR.generator_lt

-- DInput.lean
#print axioms PlanarHgas.CHR.gateCount_small
#print axioms PlanarHgas.CHR.scaleLimit_fp
#print axioms PlanarHgas.CHR.scaleLimit_pos
#print axioms PlanarHgas.CHR.valid_sign
#print axioms PlanarHgas.CHR.readMod_fp
#print axioms PlanarHgas.CHR.readMod_spec

-- DOracle.lean
#print axioms PlanarHgas.BitModel.Relative.congr
#print axioms PlanarHgas.BitModel.Relative.pre
#print axioms PlanarHgas.BitModel.Relative.post
#print axioms PlanarHgas.BitModel.Relative.cond
#print axioms PlanarHgas.BitModel.Relative.simulate
#print axioms PlanarHgas.BitModel.Relative.left
#print axioms PlanarHgas.BitModel.Relative.right
#print axioms PlanarHgas.BitModel.Relative.eliminate
#print axioms PlanarHgas.BitModel.OracleLevel.join
#print axioms PlanarHgas.BitModel.OracleLevel.trivial
#print axioms PlanarHgas.BitModel.OracleLevel.level_zero
#print axioms PlanarHgas.BitModel.DTime.oracle
#print axioms PlanarHgas.BitModel.OracleTime.zero

-- DPortion.lean
#print axioms PlanarHgas.CHR.term_fp
#print axioms PlanarHgas.CHR.term_eq

-- DScore.lean
#print axioms PlanarHgas.CHR.cofactorMod_spec
#print axioms PlanarHgas.CHR.cofactorMod_one
#print axioms PlanarHgas.CHR.contribution_one
#print axioms PlanarHgas.CHR.tally_two
#print axioms PlanarHgas.CHR.score_two

-- DSearch.lean
#print axioms PlanarHgas.BitModel.DTime.search

-- DSign.lean
#print axioms PlanarHgas.CHR.first_index
#print axioms PlanarHgas.CHR.index_three
#print axioms PlanarHgas.CHR.sign_three

-- DTime.lean
#print axioms PlanarHgas.BitModel.DTime.congr
#print axioms PlanarHgas.BitModel.DTime.map
#print axioms PlanarHgas.BitModel.DTime.pre
#print axioms PlanarHgas.BitModel.DTime.cond

-- DWitness.lean
#print axioms PlanarHgas.BitModel.InNP.timeAt_one

-- Decay.lean
#print axioms PlanarHgas.decay_bound
#print axioms PlanarHgas.decay_time
#print axioms PlanarHgas.growth_bound

-- Dense.lean
#print axioms PlanarHgas.dense_homogeneous
#print axioms PlanarHgas.dense_smooth

-- DenseAlgSum.lean
#print axioms PlanarHgas.DenseRat.value_nil
#print axioms PlanarHgas.DenseRat.value_cons
#print axioms PlanarHgas.DenseRat.checks_iff
#print axioms PlanarHgas.DenseRat.commonLcm_pos
#print axioms PlanarHgas.DenseRat.dvd_commonLcm
#print axioms PlanarHgas.DenseRat.algIntegral_spec

-- DenseDifferences.lean
#print axioms PlanarHgas.DenseRat.differencePower_spec
#print axioms PlanarHgas.DenseRat.vietaList_differences

-- DenseDiv.lean
#print axioms PlanarHgas.DenseRat.poly_quot
#print axioms PlanarHgas.DenseRat.poly_gcd
#print axioms PlanarHgas.DenseRat.separable_iff
#print axioms PlanarHgas.DenseRat.separable_iff_complex
#print axioms PlanarHgas.DenseRat.separable_iff_squarefree
#print axioms PlanarHgas.DenseRat.poly_squarefreePart
#print axioms PlanarHgas.DenseRat.gcd_mul_squarefreePart
#print axioms PlanarHgas.DenseRat.squarefreePart_eq_zero_iff
#print axioms PlanarHgas.DenseRat.squarefreePart_dvd
#print axioms PlanarHgas.DenseRat.natDegree_squarefreePart_le
#print axioms PlanarHgas.DenseRat.deg_squarefreePart_le
#print axioms PlanarHgas.DenseRat.rootMultiplicity_squarefreePart_map
#print axioms PlanarHgas.DenseRat.squarefreePart_roots_map
#print axioms PlanarHgas.DenseRat.squarefreePart_roots
#print axioms PlanarHgas.DenseRat.separable_squarefreePart_complex
#print axioms PlanarHgas.DenseRat.separable_squarefreePart
#print axioms PlanarHgas.DenseRat.squarefree_squarefreePart
#print axioms PlanarHgas.DenseRat.separable_squarefreePart_iff

-- DenseHermite.lean
#print axioms PlanarHgas.DenseRat.hermite_spec

-- DenseHermiteHeight.lean
#print axioms PlanarHgas.DenseRat.hermiteBits_mono
#print axioms PlanarHgas.DenseRat.hermite_bits

-- DenseHermiteLinear.lean
#print axioms PlanarHgas.DenseRat.coeff_poly
#print axioms PlanarHgas.DenseRat.linearSolve_spec

-- DenseHermiteReduction.lean
#print axioms PlanarHgas.DenseRat.squarefreePart_cover
#print axioms PlanarHgas.DenseRat.reducedNum_identity
#print axioms PlanarHgas.DenseRat.reducedNum_spec

-- DenseInt.lean
#print axioms PlanarHgas.DenseRat.map_intPoly
#print axioms PlanarHgas.DenseRat.coeff_intPoly

-- DenseMobius.lean
#print axioms PlanarHgas.DenseRat.Mobius.kernel_spec

-- DenseProduct.lean
#print axioms PlanarHgas.DenseRat.rootPower_spec
#print axioms PlanarHgas.DenseRat.productList_length
#print axioms PlanarHgas.DenseRat.productMonic_spec
#print axioms PlanarHgas.DenseRat.productList_map
#print axioms PlanarHgas.DenseRat.productList_complex
#print axioms PlanarHgas.DenseRat.productList_spec

-- DenseRat.lean
#print axioms PlanarHgas.DenseRat.poly_nil
#print axioms PlanarHgas.DenseRat.poly_cons
#print axioms PlanarHgas.DenseRat.poly_eval
#print axioms PlanarHgas.DenseRat.deg_eq
#print axioms PlanarHgas.DenseRat.lc_eq
#print axioms PlanarHgas.DenseRat.lc_eq_zero_iff
#print axioms PlanarHgas.DenseRat.lc_ne_zero_iff
#print axioms PlanarHgas.DenseRat.poly_add
#print axioms PlanarHgas.DenseRat.poly_scale
#print axioms PlanarHgas.DenseRat.poly_neg
#print axioms PlanarHgas.DenseRat.poly_sub
#print axioms PlanarHgas.DenseRat.poly_mul
#print axioms PlanarHgas.DenseRat.poly_deriv
#print axioms PlanarHgas.DenseRat.poly_trim
#print axioms PlanarHgas.DenseRat.poly_shift
#print axioms PlanarHgas.DenseRat.poly_rem

-- DenseRemainder.lean
#print axioms PlanarHgas.DenseRat.rem_length
#print axioms PlanarHgas.DenseRat.deg_le_length
#print axioms PlanarHgas.DenseRat.RemChain.length_le
#print axioms PlanarHgas.DenseRat.RemChain.bits

-- DenseRemainderTrace.lean
#print axioms PlanarHgas.DenseRat.divisions_length
#print axioms PlanarHgas.DenseRat.divisions_mem
#print axioms PlanarHgas.DenseRat.divisions_bits
#print axioms PlanarHgas.DenseRat.run_eq_divisions
#print axioms PlanarHgas.DenseRat.gcd_bits

-- DenseResiduePowers.lean
#print axioms PlanarHgas.DenseRat.complex_asRat
#print axioms PlanarHgas.DenseRat.residueRep_eval
#print axioms PlanarHgas.DenseRat.residuePower_spec

-- DenseResidues.lean
#print axioms PlanarHgas.DenseRat.lookupPower_eq
#print axioms PlanarHgas.DenseRat.residueList_length
#print axioms PlanarHgas.DenseRat.residueMonic_spec
#print axioms PlanarHgas.DenseRat.residueList_map
#print axioms PlanarHgas.DenseRat.residueList_spec

-- DenseRoot.lean
#print axioms PlanarHgas.DenseRat.Integrates.weighted
#print axioms PlanarHgas.DenseRat.Integrates.integrable
#print axioms PlanarHgas.DenseRat.Integrates.combine
#print axioms PlanarHgas.DenseRat.offsetFraction_spec
#print axioms PlanarHgas.DenseRat.diskPoly_spec
#print axioms PlanarHgas.DenseRat.rootFraction_spec

-- DenseVieta.lean
#print axioms PlanarHgas.DenseRat.vietaList_length
#print axioms PlanarHgas.DenseRat.vietaList_spec

-- Digits.lean
#print axioms PlanarHgas.Counting.a_testBit
#print axioms PlanarHgas.Counting.e_testBit
#print axioms PlanarHgas.Counting.high_testBit
#print axioms PlanarHgas.Counting.b_testBit

-- DirectCompile.lean
#print axioms PlanarHgas.Circuits.FO.Relative.Test.compiled

-- DirectFacts.lean
#print axioms PlanarHgas.Circuits.FO.Relative.Test.congr
#print axioms PlanarHgas.Circuits.FO.Relative.Test.or
#print axioms PlanarHgas.Circuits.FO.Relative.Test.ren
#print axioms PlanarHgas.Circuits.FO.Relative.Test.ex
#print axioms PlanarHgas.Circuits.FO.Relative.Test.fst
#print axioms PlanarHgas.Circuits.FO.Relative.Test.majority

-- DirectGraph.lean
#print axioms PlanarHgas.Circuits.FO.Relative.Graph.value_eq
#print axioms PlanarHgas.Circuits.FO.Relative.Graph.fixed
#print axioms PlanarHgas.Circuits.FO.Relative.Graph.assignment_eq
#print axioms PlanarHgas.Circuits.FO.Relative.Graph.accepts_iff
#print axioms PlanarHgas.Circuits.FO.Relative.Graph.accepts_test

-- DirectHardness.lean
#print axioms PlanarHgas.Circuits.FO.Relative.Uniform.computes
#print axioms PlanarHgas.Circuits.FO.Relative.of_serial
#print axioms PlanarHgas.Circuits.FO.Relative.of_test
#print axioms PlanarHgas.Circuits.FO.Relative.reduce
#print axioms PlanarHgas.Circuits.FO.Relative.Threshold.uniform
#print axioms PlanarHgas.Circuits.FO.Relative.complete
#print axioms PlanarHgas.Circuits.FO.Relative.gas_complete
#print axioms PlanarHgas.Circuits.FO.Relative.hls_complete
#print axioms PlanarHgas.Circuits.FO.Relative.centre_complete
#print axioms PlanarHgas.Circuits.FO.Relative.qhgas_uniform
#print axioms PlanarHgas.Circuits.FO.Relative.qhgas_complete

-- DirectPadding.lean
#print axioms PlanarHgas.Circuits.FO.Relative.length_padded
#print axioms PlanarHgas.Circuits.FO.Relative.count_padded
#print axioms PlanarHgas.Circuits.FO.Relative.majority_padded
#print axioms PlanarHgas.Circuits.FO.Relative.mem_present
#print axioms PlanarHgas.Circuits.FO.Relative.bit_padded
#print axioms PlanarHgas.Circuits.FO.Relative.Test.onPorts

-- DirectProgram.lean
#print axioms PlanarHgas.Circuits.FO.Relative.Code.correct
#print axioms PlanarHgas.Circuits.FO.Relative.Code.linear
#print axioms PlanarHgas.Circuits.FO.Relative.Code.accepts_choose

-- DirectSsr.lean
#print axioms PlanarHgas.DirectSsr.degrees
#print axioms PlanarHgas.DirectSsr.positive
#print axioms PlanarHgas.DirectSsr.quotient
#print axioms PlanarHgas.DirectSsr.value
#print axioms PlanarHgas.DirectSsr.integer_forms

-- DirectSsrField.lean
#print axioms PlanarHgas.DirectSsr.data_degree
#print axioms PlanarHgas.DirectSsr.integral_coefficients
#print axioms PlanarHgas.DirectSsr.data_spec
#print axioms PlanarHgas.DirectSsr.integral_spec

-- DivisionHeight.lean
#print axioms PlanarHgas.DenseRat.LongDivision.Row.mono
#print axioms PlanarHgas.DenseRat.LongDivision.Row.bits
#print axioms PlanarHgas.DenseRat.LongDivision.lc_mem
#print axioms PlanarHgas.DenseRat.LongDivision.abs_sized
#print axioms PlanarHgas.DenseRat.LongDivision.input
#print axioms PlanarHgas.DenseRat.LongDivision.cancel_row
#print axioms PlanarHgas.DenseRat.LongDivision.Rows.bound
#print axioms PlanarHgas.DenseRat.LongDivision.Rows.bits

-- EliminationBounds.lean
#print axioms PlanarHgas.DenseRat.Elimination.Fits.factor
#print axioms PlanarHgas.DenseRat.Elimination.Fits.scale
#print axioms PlanarHgas.DenseRat.Elimination.Fits.neg
#print axioms PlanarHgas.DenseRat.Elimination.Fits.add
#print axioms PlanarHgas.DenseRat.Elimination.System.solution
#print axioms PlanarHgas.DenseRat.Elimination.System.argument
#print axioms PlanarHgas.DenseRat.Elimination.System.project
#print axioms PlanarHgas.DenseRat.Elimination.System.cancel_bound
#print axioms PlanarHgas.DenseRat.Elimination.System.recovery

-- EliminationCost.lean
#print axioms PlanarHgas.DenseRat.Elimination.counted_eq
#print axioms PlanarHgas.DenseRat.Elimination.counted_bound

-- EliminationCramer.lean
#print axioms PlanarHgas.DenseRat.Elimination.solutionBits_mono
#print axioms PlanarHgas.DenseRat.Elimination.system_sized
#print axioms PlanarHgas.DenseRat.Elimination.sum_sized

-- EliminationHermite.lean
#print axioms PlanarHgas.DenseRat.Elimination.primitive_eq
#print axioms PlanarHgas.DenseRat.Elimination.rhs_data
#print axioms PlanarHgas.DenseRat.Elimination.column_data
#print axioms PlanarHgas.DenseRat.Elimination.hermite_system
#print axioms PlanarHgas.DenseRat.Elimination.primitive_system
#print axioms PlanarHgas.DenseRat.Elimination.primitive_bits

-- EliminationInput.lean
#print axioms PlanarHgas.DenseRat.Elimination.Fits.congr
#print axioms PlanarHgas.DenseRat.Elimination.Fits.trim
#print axioms PlanarHgas.DenseRat.Elimination.Fits.mul
#print axioms PlanarHgas.DenseRat.Elimination.Data.mono
#print axioms PlanarHgas.DenseRat.Elimination.Data.trim_length
#print axioms PlanarHgas.DenseRat.Elimination.Data.sub
#print axioms PlanarHgas.DenseRat.Elimination.Data.mul
#print axioms PlanarHgas.DenseRat.Elimination.Data.deriv
#print axioms PlanarHgas.DenseRat.Elimination.Data.rem
#print axioms PlanarHgas.DenseRat.Elimination.Data.gcd
#print axioms PlanarHgas.DenseRat.Elimination.Data.complement
#print axioms PlanarHgas.DenseRat.Elimination.factors

-- EliminationProjection.lean
#print axioms PlanarHgas.DenseRat.Elimination.solve_succ
#print axioms PlanarHgas.DenseRat.Elimination.Fits.mono
#print axioms PlanarHgas.DenseRat.Elimination.Fits.mem
#print axioms PlanarHgas.DenseRat.Elimination.Fits.of_mem
#print axioms PlanarHgas.DenseRat.Elimination.entry_lc
#print axioms PlanarHgas.DenseRat.Elimination.entry_cancel
#print axioms PlanarHgas.DenseRat.Elimination.Eliminates.start
#print axioms PlanarHgas.DenseRat.Elimination.Eliminates.step
#print axioms PlanarHgas.DenseRat.Elimination.projectedBits_mono
#print axioms PlanarHgas.DenseRat.Elimination.Eliminates.bits

-- EliminationResources.lean
#print axioms PlanarHgas.DenseRat.Elimination.eliminationBits_mono
#print axioms PlanarHgas.DenseRat.Elimination.System.resources
#print axioms PlanarHgas.DenseRat.Elimination.integer_data
#print axioms PlanarHgas.DenseRat.Elimination.hermite_linear_resources

-- EliminationTrace.lean
#print axioms PlanarHgas.DenseRat.Elimination.add_length
#print axioms PlanarHgas.DenseRat.Elimination.basis_length
#print axioms PlanarHgas.DenseRat.Elimination.basis_poly
#print axioms PlanarHgas.DenseRat.Elimination.basis_fits
#print axioms PlanarHgas.DenseRat.Elimination.solve_length
#print axioms PlanarHgas.DenseRat.Elimination.action
#print axioms PlanarHgas.DenseRat.Elimination.action_bits
#print axioms PlanarHgas.DenseRat.Elimination.solve_bits
#print axioms PlanarHgas.DenseRat.Elimination.Path.le
#print axioms PlanarHgas.DenseRat.Elimination.Path.eliminates
#print axioms PlanarHgas.DenseRat.Elimination.Path.bits
#print axioms PlanarHgas.DenseRat.Elimination.Path.length
#print axioms PlanarHgas.DenseRat.Elimination.Path.prefix
#print axioms PlanarHgas.DenseRat.Elimination.Path.solution

-- Emit.lean
#print axioms PlanarHgas.Slp.Emit.Ext.refl
#print axioms PlanarHgas.Slp.Emit.Ext.trans
#print axioms PlanarHgas.Slp.Emit.Holds.mono
#print axioms PlanarHgas.Slp.Emit.one
#print axioms PlanarHgas.Slp.Emit.Writes.ret
#print axioms PlanarHgas.Slp.Emit.Writes.use
#print axioms PlanarHgas.Slp.Emit.Writes.bind
#print axioms PlanarHgas.Slp.Emit.Writes.weaken
#print axioms PlanarHgas.Slp.Emit.Writes.imp
#print axioms PlanarHgas.Slp.Emit.Holds.read
#print axioms PlanarHgas.Slp.Emit.gate_spec
#print axioms PlanarHgas.Slp.Emit.add
#print axioms PlanarHgas.Slp.Emit.sub
#print axioms PlanarHgas.Slp.Emit.mul
#print axioms PlanarHgas.Slp.Emit.div
#print axioms PlanarHgas.Slp.Emit.zero_spec
#print axioms PlanarHgas.Slp.Emit.Writes.finish_spec
#print axioms PlanarHgas.Slp.Emit.Layout.mono
#print axioms PlanarHgas.Slp.Emit.table_spec
#print axioms PlanarHgas.Slp.Emit.sum_spec

-- EmitApprox.lean
#print axioms PlanarHgas.Slp.Emit.card_index
#print axioms PlanarHgas.Slp.Emit.companion_spec
#print axioms PlanarHgas.Slp.Emit.negI_spec
#print axioms PlanarHgas.Slp.Emit.iterate_spec
#print axioms PlanarHgas.Slp.Emit.approximation_spec
#print axioms PlanarHgas.Slp.Emit.approximationCost_mono

-- EmitBits.lean
#print axioms PlanarHgas.Slp.Emit.readProgram_programBits
#print axioms PlanarHgas.Slp.Emit.posSLP_programBits
#print axioms PlanarHgas.Slp.Emit.programBits_bound
#print axioms PlanarHgas.Slp.Emit.dense_posSLP

-- EmitChecked.lean
#print axioms PlanarHgas.Slp.Emit.denominator_check
#print axioms PlanarHgas.Slp.Emit.checkedQuery_domain
#print axioms PlanarHgas.Slp.Emit.checkedQuery_spec

-- EmitCompile.lean
#print axioms PlanarHgas.Slp.Emit.compile_eq
#print axioms PlanarHgas.Slp.Emit.compiledQuery_eq

-- EmitDense.lean
#print axioms PlanarHgas.Slp.Emit.bits_bound
#print axioms PlanarHgas.Slp.Emit.degree_eq
#print axioms PlanarHgas.Slp.Emit.denseQuery_spec
#print axioms PlanarHgas.Slp.Emit.listBits_bounds
#print axioms PlanarHgas.Slp.Emit.degree_le_length
#print axioms PlanarHgas.Slp.Emit.denseQuery_bound

-- EmitHermite.lean
#print axioms PlanarHgas.Slp.Emit.hermiteWordBound_mono
#print axioms PlanarHgas.Slp.Emit.hermiteQuery_spec
#print axioms PlanarHgas.Slp.Emit.hermite_posSLP

-- EmitInverse.lean
#print axioms PlanarHgas.Slp.Emit.pivotRow_spec
#print axioms PlanarHgas.Slp.Emit.eliminate_spec
#print axioms PlanarHgas.Slp.Emit.reduceMatrix_spec
#print axioms PlanarHgas.Slp.Emit.reduceVector_spec
#print axioms PlanarHgas.Slp.Emit.back_spec
#print axioms PlanarHgas.Slp.Emit.solve_spec
#print axioms PlanarHgas.Slp.Emit.invColumn_spec
#print axioms PlanarHgas.Slp.Emit.inverse_spec

-- EmitListing.lean
#print axioms PlanarHgas.Slp.Emit.evaluate_spec
#print axioms PlanarHgas.Slp.Emit.checkOutput_spec
#print axioms PlanarHgas.Slp.Emit.read_listing
#print axioms PlanarHgas.Slp.Emit.listing_length
#print axioms PlanarHgas.Slp.Emit.listing_bits
#print axioms PlanarHgas.Slp.Emit.denseListing_spec

-- EmitMatrix.lean
#print axioms PlanarHgas.Slp.Emit.Registers.mono
#print axioms PlanarHgas.Slp.Emit.Stores.mono
#print axioms PlanarHgas.Slp.Emit.Stores.column
#print axioms PlanarHgas.Slp.Emit.Order.univ
#print axioms PlanarHgas.Slp.Emit.Order.length
#print axioms PlanarHgas.Slp.Emit.registers_spec
#print axioms PlanarHgas.Slp.Emit.matrix_spec
#print axioms PlanarHgas.Slp.Emit.dot_spec
#print axioms PlanarHgas.Slp.Emit.product_spec
#print axioms PlanarHgas.Slp.Emit.plus_spec
#print axioms PlanarHgas.Slp.Emit.scale_spec
#print axioms PlanarHgas.Slp.Emit.basisVector_spec
#print axioms PlanarHgas.Slp.Emit.identity_spec

-- EmitNewton.lean
#print axioms PlanarHgas.Slp.Emit.integer_spec
#print axioms PlanarHgas.Slp.Emit.half_spec
#print axioms PlanarHgas.Slp.Emit.average_spec
#print axioms PlanarHgas.Slp.Emit.newton_spec
#print axioms PlanarHgas.Slp.Emit.power_spec
#print axioms PlanarHgas.Slp.Emit.poly_spec

-- EmitQuery.lean
#print axioms PlanarHgas.Slp.Emit.query_spec
#print axioms PlanarHgas.Slp.Emit.queryCost_mono

-- Energy.lean
#print axioms PlanarHgas.stable_of_pos

-- Escape.lean
#print axioms PlanarHgas.escape_time

-- Estimates.lean
#print axioms PlanarHgas.corrected_rate
#print axioms PlanarHgas.potential_difference
#print axioms PlanarHgas.polar_decay
#print axioms PlanarHgas.polar_growth

-- Even.lean
#print axioms PlanarHgas.equilibriumLine_of_even_noExpandingRay

-- ExactBits.lean
#print axioms PlanarHgas.BitModel.coefficientBits_le
#print axioms PlanarHgas.BitModel.coefficientBits_zero
#print axioms PlanarHgas.BitModel.emitter_overhead
#print axioms PlanarHgas.BitModel.coefficientBits_small
#print axioms PlanarHgas.BitModel.Builder.preciseNumbers_fp
#print axioms PlanarHgas.BitModel.Builder.preciseWord_fp
#print axioms PlanarHgas.BitModel.Builder.preciseWord_spec

-- Examples.lean
#print axioms PlanarHgas.lf_cubic_turn
#print axioms PlanarHgas.lf_cubic_gas
#print axioms PlanarHgas.parameter_cubic_turn
#print axioms PlanarHgas.parameter_cubic_gas
#print axioms PlanarHgas.parameter_cubic_centre
#print axioms PlanarHgas.parameter_cubic_periodic

-- Extension.lean
#print axioms PlanarHgas.uniform_extension

-- FOAdd.lean
#print axioms PlanarHgas.Circuits.FO.Value.add
#print axioms PlanarHgas.Circuits.FO.Value.sub
#print axioms PlanarHgas.Circuits.FO.Value.size

-- FOAddresses.lean
#print axioms PlanarHgas.Circuits.FO.Relative.Address.roundtrip
#print axioms PlanarHgas.Circuits.FO.Relative.Address.check_iff
#print axioms PlanarHgas.Circuits.FO.Relative.Address.normalize_eq
#print axioms PlanarHgas.Circuits.FO.Relative.Address.normalize_length
#print axioms PlanarHgas.Circuits.FO.Relative.Address.prepare_eq
#print axioms PlanarHgas.Circuits.FO.Relative.Address.prepare_fits
#print axioms PlanarHgas.Circuits.FO.Relative.Address.linear
#print axioms PlanarHgas.Circuits.FO.Relative.Uniform.addressed
#print axioms PlanarHgas.Circuits.FO.Relative.addressed_of_schema

-- FOArithmetic.lean
#print axioms PlanarHgas.Circuits.FO.Bare.ite
#print axioms PlanarHgas.Circuits.FO.Bare.const
#print axioms PlanarHgas.Circuits.FO.Value.congr
#print axioms PlanarHgas.Circuits.FO.Value.ite
#print axioms PlanarHgas.Circuits.FO.Value.read
#print axioms PlanarHgas.Circuits.FO.Value.div
#print axioms PlanarHgas.Circuits.FO.Value.mod
#print axioms PlanarHgas.Circuits.FO.Bare.atArg
#print axioms PlanarHgas.Circuits.FO.Value.atArg
#print axioms PlanarHgas.Circuits.FO.Value.slide
#print axioms PlanarHgas.Circuits.FO.Bare.slide
#print axioms PlanarHgas.Circuits.FO.Value.power
#print axioms PlanarHgas.Circuits.FO.sum_flat

-- FOBare.lean
#print axioms PlanarHgas.Circuits.FO.Name.term
#print axioms PlanarHgas.Circuits.FO.Name.fst
#print axioms PlanarHgas.Circuits.FO.Name.snd
#print axioms PlanarHgas.Circuits.FO.Bare.form
#print axioms PlanarHgas.Circuits.FO.Bare.congr
#print axioms PlanarHgas.Circuits.FO.Bare.or
#print axioms PlanarHgas.Circuits.FO.Bare.imp
#print axioms PlanarHgas.Circuits.FO.Bare.iff
#print axioms PlanarHgas.Circuits.FO.Ren.fst
#print axioms PlanarHgas.Circuits.FO.Ren.up
#print axioms PlanarHgas.Circuits.FO.Ren.pair
#print axioms PlanarHgas.Circuits.FO.Name.ren
#print axioms PlanarHgas.Circuits.FO.Bare.ren
#print axioms PlanarHgas.Circuits.FO.Bare.fst
#print axioms PlanarHgas.Circuits.FO.Value.name
#print axioms PlanarHgas.Circuits.FO.Value.const
#print axioms PlanarHgas.Circuits.FO.Value.snd
#print axioms PlanarHgas.Circuits.FO.Value.ren
#print axioms PlanarHgas.Circuits.FO.Value.fst
#print axioms PlanarHgas.Circuits.FO.Value.bind
#print axioms PlanarHgas.Circuits.FO.Value.eq
#print axioms PlanarHgas.Circuits.FO.Value.lt
#print axioms PlanarHgas.Circuits.FO.Value.le
#print axioms PlanarHgas.Circuits.FO.Value.bit
#print axioms PlanarHgas.Circuits.FO.Value.ex
#print axioms PlanarHgas.Circuits.FO.Value.all

-- FOBinary.lean
#print axioms PlanarHgas.Circuits.FO.length_value
#print axioms PlanarHgas.Circuits.FO.width_value
#print axioms PlanarHgas.Circuits.FO.present_integer
#print axioms PlanarHgas.Circuits.FO.binary_presented
#print axioms PlanarHgas.Circuits.FO.binary_positive
#print axioms PlanarHgas.Circuits.FO.binary_disc
#print axioms PlanarHgas.Circuits.FO.decoded

-- FOBlocks.lean
#print axioms PlanarHgas.Circuits.FO.Powers.split
#print axioms PlanarHgas.Circuits.FO.Powers.chunk_le
#print axioms PlanarHgas.Circuits.FO.Powers.last
#print axioms PlanarHgas.Circuits.FO.Powers.first
#print axioms PlanarHgas.Circuits.FO.Powers.chunk_def
#print axioms PlanarHgas.Circuits.FO.radix_lower
#print axioms PlanarHgas.Circuits.FO.radix_def
#print axioms PlanarHgas.Circuits.FO.power_test

-- FOCircuit.lean
#print axioms PlanarHgas.Circuits.FO.Fixed.pair
#print axioms PlanarHgas.Circuits.FO.Term.bound
#print axioms PlanarHgas.Circuits.FO.Form.realizable
#print axioms PlanarHgas.Circuits.FO.Uniform.computes

-- FOClassification.lean
#print axioms PlanarHgas.Circuits.FO.fixed_uniform
#print axioms PlanarHgas.Circuits.FO.gas_uniform
#print axioms PlanarHgas.Circuits.FO.hls_uniform
#print axioms PlanarHgas.Circuits.FO.centre_uniform
#print axioms PlanarHgas.Circuits.FO.gas_complete
#print axioms PlanarHgas.Circuits.FO.hls_complete
#print axioms PlanarHgas.Circuits.FO.centre_complete

-- FOComparison.lean
#print axioms PlanarHgas.Circuits.FO.compare_totals
#print axioms PlanarHgas.Circuits.FO.Presented.positive

-- FOCounting.lean
#print axioms PlanarHgas.Circuits.FO.Value.sum

-- FODirect.lean
#print axioms PlanarHgas.Circuits.FO.Serial.compile
#print axioms PlanarHgas.Circuits.FO.Serial.direct

-- FODlog.lean
#print axioms PlanarHgas.Circuits.FO.Serial.direct_of_schema
#print axioms PlanarHgas.Circuits.FO.Serial.gas
#print axioms PlanarHgas.Circuits.FO.Serial.hls
#print axioms PlanarHgas.Circuits.FO.Serial.centre
#print axioms PlanarHgas.Circuits.FO.Serial.reduce

-- FOEvaluation.lean
#print axioms PlanarHgas.Circuits.FO.Decides.inP_of_oracle
#print axioms PlanarHgas.Circuits.FO.majority_inP
#print axioms PlanarHgas.Circuits.FO.Decides.inP
#print axioms PlanarHgas.Circuits.FO.gas_inP
#print axioms PlanarHgas.Circuits.FO.hls_inP
#print axioms PlanarHgas.Circuits.FO.centre_inP
#print axioms PlanarHgas.Circuits.FO.qhgas_inP

-- FOHardness.lean
#print axioms PlanarHgas.Circuits.FO.Form.substitute
#print axioms PlanarHgas.Circuits.FO.Implements.hard
#print axioms PlanarHgas.Circuits.FO.Form.oracle_length
#print axioms PlanarHgas.Circuits.FO.implements_gas
#print axioms PlanarHgas.Circuits.FO.implements_shifted
#print axioms PlanarHgas.Circuits.FO.gas_uniform_hard
#print axioms PlanarHgas.Circuits.FO.hls_uniform_hard
#print axioms PlanarHgas.Circuits.FO.centre_uniform_hard

-- FOIndex.lean
#print axioms PlanarHgas.Circuits.FO.Term.pow
#print axioms PlanarHgas.Circuits.FO.Term.snd
#print axioms PlanarHgas.Circuits.FO.Term.fst
#print axioms PlanarHgas.Circuits.FO.Form.congr
#print axioms PlanarHgas.Circuits.FO.Form.const
#print axioms PlanarHgas.Circuits.FO.Form.le
#print axioms PlanarHgas.Circuits.FO.Form.or
#print axioms PlanarHgas.Circuits.FO.Form.imp
#print axioms PlanarHgas.Circuits.FO.Form.all
#print axioms PlanarHgas.Circuits.FO.Form.boolEx
#print axioms PlanarHgas.Circuits.FO.Form.fixedEx
#print axioms PlanarHgas.Circuits.FO.Rename.fst
#print axioms PlanarHgas.Circuits.FO.Rename.up
#print axioms PlanarHgas.Circuits.FO.Rename.pair
#print axioms PlanarHgas.Circuits.FO.Term.rename
#print axioms PlanarHgas.Circuits.FO.Form.rename
#print axioms PlanarHgas.Circuits.FO.Source.fst
#print axioms PlanarHgas.Circuits.FO.Source.read

-- FOLiteral.lean
#print axioms PlanarHgas.Circuits.FO.Term.value
#print axioms PlanarHgas.Circuits.FO.Form.bare
#print axioms PlanarHgas.Circuits.FO.bare_iff
#print axioms PlanarHgas.Circuits.FO.gas_selection
#print axioms PlanarHgas.Circuits.FO.shifted_selection
#print axioms PlanarHgas.Circuits.FO.BITUniform.computes
#print axioms PlanarHgas.Circuits.FO.UniformHard.bit
#print axioms PlanarHgas.Circuits.FO.gas_bit_hard
#print axioms PlanarHgas.Circuits.FO.hls_bit_hard
#print axioms PlanarHgas.Circuits.FO.centre_bit_hard

-- FOMultiply.lean
#print axioms PlanarHgas.Circuits.FO.Value.mul

-- FOPosition.lean
#print axioms PlanarHgas.Circuits.FO.Term.sigma
#print axioms PlanarHgas.Circuits.FO.highest_def
#print axioms PlanarHgas.Circuits.FO.padding_def
#print axioms PlanarHgas.Circuits.FO.middle_def
#print axioms PlanarHgas.Circuits.FO.pad_bound_def
#print axioms PlanarHgas.Circuits.FO.gas_length_def
#print axioms PlanarHgas.Circuits.FO.ePos_def
#print axioms PlanarHgas.Circuits.FO.highPos_def
#print axioms PlanarHgas.Circuits.FO.midPos_def
#print axioms PlanarHgas.Circuits.FO.gas_mark_def
#print axioms PlanarHgas.Circuits.FO.gas_bit_def

-- FOPowers.lean
#print axioms PlanarHgas.Circuits.FO.Powers.total_single
#print axioms PlanarHgas.Circuits.FO.Powers.total_append
#print axioms PlanarHgas.Circuits.FO.Powers.total_times
#print axioms PlanarHgas.Circuits.FO.Presented.indicator
#print axioms PlanarHgas.Circuits.FO.Presented.zero
#print axioms PlanarHgas.Circuits.FO.Presented.one
#print axioms PlanarHgas.Circuits.FO.Presented.neg
#print axioms PlanarHgas.Circuits.FO.Presented.add
#print axioms PlanarHgas.Circuits.FO.Presented.mul

-- FOProductTape.lean
#print axioms PlanarHgas.Circuits.FO.Tape.block_short
#print axioms PlanarHgas.Circuits.FO.Tape.sequence_sound
#print axioms PlanarHgas.Circuits.FO.Tape.sequence_complete

-- FOProjection.lean
#print axioms PlanarHgas.Circuits.FO.Index.congr
#print axioms PlanarHgas.Circuits.FO.Tuples.index
#print axioms PlanarHgas.Circuits.FO.projection

-- FOQuasi.lean
#print axioms PlanarHgas.FixedQuasi.length_row
#print axioms PlanarHgas.Circuits.FO.presented_disc
#print axioms PlanarHgas.Circuits.FO.qhgas_uniform

-- FOQuasiHard.lean
#print axioms PlanarHgas.FixedQuasi.select_iff
#print axioms PlanarHgas.FixedQuasi.output_bit
#print axioms PlanarHgas.Circuits.FO.qhgas_bit_def
#print axioms PlanarHgas.Circuits.FO.qhgas_length_def
#print axioms PlanarHgas.Circuits.FO.implements_qhgas
#print axioms PlanarHgas.Circuits.FO.qhgas_complete

-- FOResidue.lean
#print axioms PlanarHgas.Circuits.FO.Small.fst
#print axioms PlanarHgas.Circuits.FO.product_mod_def

-- FOScan.lean
#print axioms PlanarHgas.Circuits.FO.Serial.alternate_bound
#print axioms PlanarHgas.Circuits.FO.Serial.bit_alternate
#print axioms PlanarHgas.Circuits.FO.Serial.lookup_spec
#print axioms PlanarHgas.Circuits.FO.Serial.magnitude_bit
#print axioms PlanarHgas.Circuits.FO.Serial.borrow_spec

-- FOSchema.lean
#print axioms PlanarHgas.Circuits.FO.Tuples.schema
#print axioms PlanarHgas.Circuits.FO.Schema.tuples
#print axioms PlanarHgas.Circuits.FO.Schema.independent

-- FOSerial.lean
#print axioms PlanarHgas.Circuits.FO.Serial.magnitude_powerTrack
#print axioms PlanarHgas.Circuits.FO.Serial.length_powerTrack
#print axioms PlanarHgas.Circuits.FO.Serial.Register.correct
#print axioms PlanarHgas.Circuits.FO.Serial.Register.linear
#print axioms PlanarHgas.Circuits.FO.Serial.Program.correct
#print axioms PlanarHgas.Circuits.FO.Serial.Program.linear
#print axioms PlanarHgas.Circuits.FO.Serial.Program.accepts_eq
#print axioms PlanarHgas.Circuits.FO.Serial.Program.accepts_or
#print axioms PlanarHgas.Circuits.FO.Serial.Program.accepts_choose
#print axioms PlanarHgas.Circuits.FO.Serial.Program.accepts_ask

-- FOShifted.lean
#print axioms PlanarHgas.Circuits.FO.shifted_length_def
#print axioms PlanarHgas.Circuits.FO.shifted_mark_def
#print axioms PlanarHgas.Circuits.FO.shifted_bit_def

-- FOTape.lean
#print axioms PlanarHgas.Circuits.FO.Value.by_bits
#print axioms PlanarHgas.Circuits.FO.Value.min
#print axioms PlanarHgas.Circuits.FO.pow_size_bound
#print axioms PlanarHgas.Circuits.FO.Value.shift_size
#print axioms PlanarHgas.Circuits.FO.Tape.cell_bit
#print axioms PlanarHgas.Circuits.FO.Tape.cell_trunc
#print axioms PlanarHgas.Circuits.FO.Tape.pack
#print axioms PlanarHgas.Circuits.FO.Tape.width_pos
#print axioms PlanarHgas.Circuits.FO.Tape.width_ge
#print axioms PlanarHgas.Circuits.FO.Tape.bound
#print axioms PlanarHgas.Circuits.FO.Value.width
#print axioms PlanarHgas.Circuits.FO.Value.offset
#print axioms PlanarHgas.Circuits.FO.Value.cell

-- FOTuples.lean
#print axioms PlanarHgas.Circuits.FO.capacity_le
#print axioms PlanarHgas.Circuits.FO.Tuples.congr
#print axioms PlanarHgas.Circuits.FO.Tuples.bare
#print axioms PlanarHgas.Circuits.FO.Scoped.extend
#print axioms PlanarHgas.Circuits.FO.Term.cap
#print axioms PlanarHgas.Circuits.FO.Bare.tuples

-- FOUniform.lean
#print axioms PlanarHgas.Circuits.FO.Schema.bound
#print axioms PlanarHgas.Circuits.FO.root_tuples_iff
#print axioms PlanarHgas.Circuits.FO.Schema.at_length
#print axioms PlanarHgas.Circuits.FO.Schema.resources
#print axioms PlanarHgas.Circuits.FO.decides_iff
#print axioms PlanarHgas.Circuits.FO.Decides.computes
#print axioms PlanarHgas.Circuits.FO.BITHard.hard
#print axioms PlanarHgas.Circuits.FO.gas_hard
#print axioms PlanarHgas.Circuits.FO.hls_hard
#print axioms PlanarHgas.Circuits.FO.centre_hard
#print axioms PlanarHgas.Circuits.FO.gas_ports
#print axioms PlanarHgas.Circuits.FO.shifted_ports

-- FPAlgBits.lean
#print axioms PlanarHgas.BitModel.log2_succ
#print axioms PlanarHgas.BitModel.emitBits_bound
#print axioms PlanarHgas.BitModel.emitBits_fp
#print axioms PlanarHgas.BitModel.clog_succ
#print axioms PlanarHgas.BitModel.sigma0_fp

-- FPAlgDisk.lean
#print axioms PlanarHgas.BitModel.simpleMonic_fp
#print axioms PlanarHgas.BitModel.simpleList_fp
#print axioms PlanarHgas.BitModel.diskPoly_fp
#print axioms PlanarHgas.BitModel.sepBits_fp
#print axioms PlanarHgas.BitModel.widthBits_fp
#print axioms PlanarHgas.BitModel.halveLabel_fp
#print axioms PlanarHgas.BitModel.bisectLabel_fp
#print axioms PlanarHgas.BitModel.selectDisk_fp

-- FPAlgFold.lean
#print axioms PlanarHgas.BitModel.FractionFP.bound
#print axioms PlanarHgas.BitModel.FractionFP.bits_le
#print axioms PlanarHgas.BitModel.FractionFP.fold_fp
#print axioms PlanarHgas.BitModel.weighted_fp
#print axioms PlanarHgas.BitModel.combine_fp
#print axioms PlanarHgas.BitModel.combineAll_fp

-- FPAlgKernel.lean
#print axioms PlanarHgas.BitModel.gaussPlus_fp
#print axioms PlanarHgas.BitModel.gaussTimes_fp
#print axioms PlanarHgas.BitModel.gaussDot_fp
#print axioms PlanarHgas.BitModel.gaussConst_fp
#print axioms PlanarHgas.BitModel.gaussLinear_fp
#print axioms PlanarHgas.BitModel.gaussSum_fp
#print axioms PlanarHgas.BitModel.FP.gaussPower
#print axioms PlanarHgas.BitModel.FP.gaussPull
#print axioms PlanarHgas.BitModel.kernel_fp
#print axioms PlanarHgas.BitModel.rootFraction_fp

-- FPAlgLcm.lean
#print axioms PlanarHgas.BitModel.FP.nsize
#print axioms PlanarHgas.BitModel.FP.nmax
#print axioms PlanarHgas.BitModel.natGcd_fp
#print axioms PlanarHgas.BitModel.natLcm_fp
#print axioms PlanarHgas.BitModel.commonLcm_fp
#print axioms PlanarHgas.BitModel.integerPair_fp

-- FPAlgReduction.lean
#print axioms PlanarHgas.BitModel.offsetFraction_fp
#print axioms PlanarHgas.BitModel.sumFraction_fp
#print axioms PlanarHgas.BitModel.algIntegral_fp
#print axioms PlanarHgas.BitModel.algToIntegral_fp
#print axioms PlanarHgas.BitModel.algsum_reduces_intsign

-- FPAlgebraic.lean
#print axioms PlanarHgas.BitModel.summandBits_fp
#print axioms PlanarHgas.BitModel.algBits_fp
#print axioms PlanarHgas.BitModel.readSummand_fp
#print axioms PlanarHgas.BitModel.readAlg_fp

-- FPBezout.lean
#print axioms PlanarHgas.BitModel.Bezout.step_fp
#print axioms PlanarHgas.BitModel.Bezout.value
#print axioms PlanarHgas.BitModel.Bezout.step_bound
#print axioms PlanarHgas.BitModel.Bezout.run_bound
#print axioms PlanarHgas.BitModel.Bezout.run_fp
#print axioms PlanarHgas.BitModel.gcdA_fp
#print axioms PlanarHgas.BitModel.offset_fp
#print axioms PlanarHgas.BitModel.residualDegree_fp
#print axioms PlanarHgas.BitModel.slots_fp

-- FPBlocks.lean
#print axioms PlanarHgas.BitModel.FP.block
#print axioms PlanarHgas.BitModel.pairs_size
#print axioms PlanarHgas.BitModel.pairs_fp

-- FPCharpoly.lean
#print axioms PlanarHgas.BitModel.charpolyList_fp
#print axioms PlanarHgas.BitModel.charpolyList_matrix
#print axioms PlanarHgas.BitModel.charpolyList_spec

-- FPCharpolyPowers.lean
#print axioms PlanarHgas.BitModel.Char.sumZ
#print axioms PlanarHgas.BitModel.Char.entry_fp
#print axioms PlanarHgas.BitModel.Char.dimension
#print axioms PlanarHgas.BitModel.Char.identity_fp
#print axioms PlanarHgas.BitModel.Char.product_fp
#print axioms PlanarHgas.BitModel.Char.product_table
#print axioms PlanarHgas.BitModel.Char.iterate_table
#print axioms PlanarHgas.BitModel.Char.matrix_bound
#print axioms PlanarHgas.BitModel.Char.power_fp
#print axioms PlanarHgas.BitModel.Char.diagonalEntries_fp
#print axioms PlanarHgas.BitModel.Char.diagonal_trace
#print axioms PlanarHgas.BitModel.Char.trace_term

-- FPCharpolySize.lean
#print axioms PlanarHgas.BitModel.Char.table_length
#print axioms PlanarHgas.BitModel.Char.entry_table
#print axioms PlanarHgas.BitModel.Char.matrix_table
#print axioms PlanarHgas.BitModel.Char.entry_bound
#print axioms PlanarHgas.BitModel.Char.power_bound
#print axioms PlanarHgas.BitModel.Char.table_bits
#print axioms PlanarHgas.BitModel.Char.charpoly_bound

-- FPCharpolyTrace.lean
#print axioms PlanarHgas.BitModel.Char.spectrum_card
#print axioms PlanarHgas.BitModel.Char.trace_power
#print axioms PlanarHgas.BitModel.Char.factorization
#print axioms PlanarHgas.BitModel.Char.vieta_charpoly
#print axioms PlanarHgas.BitModel.Char.vieta_coeff

-- FPClear.lean
#print axioms PlanarHgas.BitModel.nat_prod_bits
#print axioms PlanarHgas.BitModel.nat_prod_fp
#print axioms PlanarHgas.BitModel.common_fp
#print axioms PlanarHgas.BitModel.clear_fp
#print axioms PlanarHgas.BitModel.clearPair_fp
#print axioms PlanarHgas.BitModel.radial_fp
#print axioms PlanarHgas.BitModel.angularPoly_fp
#print axioms PlanarHgas.BitModel.rotate_fp
#print axioms PlanarHgas.BitModel.rotate_arrays
#print axioms PlanarHgas.BitModel.fixedPair_fp

-- FPComparisonBits.lean
#print axioms PlanarHgas.ComparisonBits.read_encode
#print axioms PlanarHgas.ComparisonBits.encode_fp
#print axioms PlanarHgas.ComparisonBits.read_fp

-- FPCompilerState.lean
#print axioms PlanarHgas.BitModel.Compiler.lookup_snapshot
#print axioms PlanarHgas.BitModel.Compiler.offsets
#print axioms PlanarHgas.BitModel.Compiler.snapshot_step
#print axioms PlanarHgas.BitModel.Compiler.run_listing
#print axioms PlanarHgas.BitModel.Compiler.run_typed
#print axioms PlanarHgas.BitModel.Compiler.snapshot_bits
#print axioms PlanarHgas.BitModel.Compiler.run_fp

-- FPConditional.lean
#print axioms PlanarHgas.BitModel.Small.evaluate
#print axioms PlanarHgas.BitModel.sumLength
#print axioms PlanarHgas.BitModel.estimate_fp
#print axioms PlanarHgas.BitModel.approxNegative_fp
#print axioms PlanarHgas.BitModel.conditional_inP
#print axioms PlanarHgas.BitModel.separation_consequences

-- FPDense.lean
#print axioms PlanarHgas.BitModel.coefs_box
#print axioms PlanarHgas.BitModel.coefs_bits
#print axioms PlanarHgas.BitModel.coefs_le
#print axioms PlanarHgas.BitModel.eval_growthPoly
#print axioms PlanarHgas.BitModel.trim_fp
#print axioms PlanarHgas.BitModel.deg_fp
#print axioms PlanarHgas.BitModel.lc_fp
#print axioms PlanarHgas.BitModel.scale_fp
#print axioms PlanarHgas.BitModel.neg_fp
#print axioms PlanarHgas.BitModel.add_fp
#print axioms PlanarHgas.BitModel.sub_fp
#print axioms PlanarHgas.BitModel.mul_fp

-- FPDenseChain.lean
#print axioms PlanarHgas.BitModel.DenseChain.advance_fp
#print axioms PlanarHgas.BitModel.DenseChain.exact_run
#print axioms PlanarHgas.BitModel.DenseChain.invariant
#print axioms PlanarHgas.BitModel.DenseChain.eval_chainPoly
#print axioms PlanarHgas.BitModel.DenseChain.run_fp

-- FPDenseDiv.lean
#print axioms PlanarHgas.BitModel.DenseDivision.current_box
#print axioms PlanarHgas.BitModel.DenseDivision.acc_box
#print axioms PlanarHgas.BitModel.DenseDivision.run_fp
#print axioms PlanarHgas.BitModel.rem_fp
#print axioms PlanarHgas.BitModel.quot_fp

-- FPDenseEval.lean
#print axioms PlanarHgas.BitModel.value_sized
#print axioms PlanarHgas.BitModel.value_fp
#print axioms PlanarHgas.BitModel.signQ_fp
#print axioms PlanarHgas.BitModel.paritySign_fp
#print axioms PlanarHgas.BitModel.ends_fp
#print axioms PlanarHgas.BitModel.deriv_fp

-- FPDenseLabel.lean
#print axioms PlanarHgas.BitModel.intervalCount_fp
#print axioms PlanarHgas.BitModel.validLabel_fp
#print axioms PlanarHgas.BitModel.checks_fp

-- FPDenseStep.lean
#print axioms PlanarHgas.BitModel.FP.shift
#print axioms PlanarHgas.BitModel.DenseDivision.advance_fp
#print axioms PlanarHgas.BitModel.DenseDivision.finish_fp
#print axioms PlanarHgas.BitModel.DenseDivision.stopped
#print axioms PlanarHgas.BitModel.DenseDivision.rem_eq
#print axioms PlanarHgas.BitModel.DenseDivision.quot_eq
#print axioms PlanarHgas.BitModel.DenseDivision.advance_row

-- FPDenseSturm.lean
#print axioms PlanarHgas.BitModel.gcd_fp
#print axioms PlanarHgas.BitModel.separable_fp
#print axioms PlanarHgas.BitModel.squarefreePart_fp
#print axioms PlanarHgas.BitModel.sturmRun_fp
#print axioms PlanarHgas.BitModel.query_fp
#print axioms PlanarHgas.BitModel.rootFree_fp
#print axioms PlanarHgas.BitModel.positive_fp
#print axioms PlanarHgas.BitModel.negativeAtRoots_fp

-- FPDirectSsr.lean
#print axioms PlanarHgas.DirectSsr.term_fp
#print axioms PlanarHgas.DirectSsr.forms_fp
#print axioms PlanarHgas.DirectSsr.integerForms_fp
#print axioms PlanarHgas.DirectSsr.integral_fp
#print axioms PlanarHgas.DirectSsr.data_fp
#print axioms PlanarHgas.DirectSsr.parse_fp
#print axioms PlanarHgas.DirectSsr.parse_spec
#print axioms PlanarHgas.DirectSsr.toField_fp
#print axioms PlanarHgas.DirectSsr.toIntegral_fp
#print axioms PlanarHgas.DirectSsr.toField_spec
#print axioms PlanarHgas.DirectSsr.toIntegral_spec
#print axioms PlanarHgas.DirectSsr.output
#print axioms PlanarHgas.DirectSsr.machines

-- FPDominated.lean
#print axioms PlanarHgas.BitModel.nonpositive_fp
#print axioms PlanarHgas.BitModel.nonpositiveAtZeros_fp
#print axioms PlanarHgas.BitModel.Small.range
#print axioms PlanarHgas.BitModel.Small.min
#print axioms PlanarHgas.BitModel.FP.atOrder
#print axioms PlanarHgas.BitModel.dominated_fp

-- FPEmitCode.lean
#print axioms PlanarHgas.BitModel.ratListing_length

-- FPEmitCompile.lean
#print axioms PlanarHgas.BitModel.compileWords_fp
#print axioms PlanarHgas.BitModel.compileWords_spec

-- FPEmitNumbers.lean
#print axioms PlanarHgas.BitModel.emitNumbers_fp

-- FPFields.lean
#print axioms PlanarHgas.BitModel.writeField_fp
#print axioms PlanarHgas.BitModel.write_arrays
#print axioms PlanarHgas.BitModel.split_arrays
#print axioms PlanarHgas.BitModel.FP.and
#print axioms PlanarHgas.BitModel.split_arrays_fp
#print axioms PlanarHgas.BitModel.readField_fp
#print axioms PlanarHgas.BitModel.processField_fp

-- FPForward.lean
#print axioms PlanarHgas.BitModel.algToGas_fp
#print axioms PlanarHgas.BitModel.algsum_reduces_hgas
#print axioms PlanarHgas.BitModel.algsum_reduces_qhgas
#print axioms PlanarHgas.BitModel.algsum_reduces_type
#print axioms PlanarHgas.BitModel.ssr_reduces_hgas
#print axioms PlanarHgas.BitModel.ssr_reduces_type
#print axioms PlanarHgas.BitModel.hgas_consequences

-- FPFuel.lean
#print axioms PlanarHgas.BitModel.poly_ticks
#print axioms PlanarHgas.BitModel.FP.unary
#print axioms PlanarHgas.BitModel.FP.replicate
#print axioms PlanarHgas.BitModel.FP.width

-- FPGas.lean
#print axioms PlanarHgas.BitModel.vertical_fp
#print axioms PlanarHgas.BitModel.vertical_arrays
#print axioms PlanarHgas.BitModel.ray_fp
#print axioms PlanarHgas.BitModel.ray_arrays
#print axioms PlanarHgas.BitModel.attracts_arrays
#print axioms PlanarHgas.BitModel.attracts_fp
#print axioms PlanarHgas.BitModel.gasInstance_fp
#print axioms PlanarHgas.BitModel.gasToIntegral_fp
#print axioms PlanarHgas.BitModel.hgas_reduces_intsign
#print axioms PlanarHgas.BitModel.hgas_inP_iff_intsign
#print axioms PlanarHgas.BitModel.hgas_reduces_type
#print axioms PlanarHgas.BitModel.rotationLists_fp
#print axioms PlanarHgas.BitModel.rotation_arrays

-- FPGenBody.lean
#print axioms PlanarHgas.BitModel.Builder.generate_build
#print axioms PlanarHgas.BitModel.Builder.finish_build
#print axioms PlanarHgas.BitModel.Builder.send_iterate
#print axioms PlanarHgas.BitModel.Builder.send_generate
#print axioms PlanarHgas.BitModel.Builder.completed_fp
#print axioms PlanarHgas.BitModel.Builder.completed_eq

-- FPGenCompanion.lean
#print axioms PlanarHgas.BitModel.Builder.companion_build
#print axioms PlanarHgas.BitModel.Builder.negEntry_build
#print axioms PlanarHgas.BitModel.Builder.seed_build
#print axioms PlanarHgas.BitModel.Builder.send_companion
#print axioms PlanarHgas.BitModel.Builder.send_negEntry
#print axioms PlanarHgas.BitModel.Builder.send_seed

-- FPGenGate.lean
#print axioms PlanarHgas.BitModel.Builder.Build.seq
#print axioms PlanarHgas.BitModel.Builder.Safe.rev
#print axioms PlanarHgas.BitModel.Builder.Safe.mapWith
#print axioms PlanarHgas.BitModel.Builder.emit_build
#print axioms PlanarHgas.BitModel.Builder.Sends.pure
#print axioms PlanarHgas.BitModel.Builder.Sends.bind
#print axioms PlanarHgas.BitModel.Builder.Sends.weaken
#print axioms PlanarHgas.BitModel.Builder.send_emit
#print axioms PlanarHgas.BitModel.Builder.send_zero
#print axioms PlanarHgas.BitModel.Builder.nil_build

-- FPGenInteger.lean
#print axioms PlanarHgas.BitModel.Builder.halve_safe
#print axioms PlanarHgas.BitModel.Builder.start_build
#print axioms PlanarHgas.BitModel.Builder.double_build
#print axioms PlanarHgas.BitModel.Builder.integer_build
#print axioms PlanarHgas.BitModel.Builder.send_integer

-- FPGenInverse.lean
#print axioms PlanarHgas.BitModel.Builder.get_fill
#print axioms PlanarHgas.BitModel.Builder.fill_safe
#print axioms PlanarHgas.BitModel.Builder.Safe.choose
#print axioms PlanarHgas.BitModel.Builder.basis_build
#print axioms PlanarHgas.BitModel.Builder.identity_build
#print axioms PlanarHgas.BitModel.Builder.invColumn_build
#print axioms PlanarHgas.BitModel.Builder.insertCol_build
#print axioms PlanarHgas.BitModel.Builder.inverse_build
#print axioms PlanarHgas.BitModel.Builder.key_mem
#print axioms PlanarHgas.BitModel.Builder.slot_mem
#print axioms PlanarHgas.BitModel.Builder.send_basis
#print axioms PlanarHgas.BitModel.Builder.send_identity
#print axioms PlanarHgas.BitModel.Builder.send_invColumn
#print axioms PlanarHgas.BitModel.Builder.send_columns
#print axioms PlanarHgas.BitModel.Builder.send_inverse

-- FPGenLoop.lean
#print axioms PlanarHgas.BitModel.Builder.scan_build
#print axioms PlanarHgas.BitModel.Builder.descend_build

-- FPGenMatrix.lean
#print axioms PlanarHgas.BitModel.Builder.product_build
#print axioms PlanarHgas.BitModel.Builder.plus_build
#print axioms PlanarHgas.BitModel.Builder.scale_build
#print axioms PlanarHgas.BitModel.Builder.half_build
#print axioms PlanarHgas.BitModel.Builder.average_build
#print axioms PlanarHgas.BitModel.Builder.key_inj
#print axioms PlanarHgas.BitModel.Builder.slot_inj
#print axioms PlanarHgas.BitModel.Builder.send_product
#print axioms PlanarHgas.BitModel.Builder.send_plus
#print axioms PlanarHgas.BitModel.Builder.send_scale
#print axioms PlanarHgas.BitModel.Builder.send_half
#print axioms PlanarHgas.BitModel.Builder.send_average

-- FPGenNewton.lean
#print axioms PlanarHgas.BitModel.Builder.next_build
#print axioms PlanarHgas.BitModel.Builder.newton_build
#print axioms PlanarHgas.BitModel.Builder.power_build
#print axioms PlanarHgas.BitModel.Builder.send_newton
#print axioms PlanarHgas.BitModel.Builder.send_power

-- FPGenPass.lean
#print axioms PlanarHgas.BitModel.Builder.pass_build

-- FPGenPivot.lean
#print axioms PlanarHgas.BitModel.Builder.eliminate_build
#print axioms PlanarHgas.BitModel.Builder.pivot_build
#print axioms PlanarHgas.BitModel.Builder.rhs_build
#print axioms PlanarHgas.BitModel.Builder.reduceMatrix_build
#print axioms PlanarHgas.BitModel.Builder.reduceVector_build
#print axioms PlanarHgas.BitModel.Builder.forward_build

-- FPGenPoly.lean
#print axioms PlanarHgas.BitModel.Builder.power_of
#print axioms PlanarHgas.BitModel.Builder.polynomial_build
#print axioms PlanarHgas.BitModel.Builder.send_polynomial

-- FPGenQuery.lean
#print axioms PlanarHgas.BitModel.Builder.configured_fp
#print axioms PlanarHgas.BitModel.Builder.generated_fp
#print axioms PlanarHgas.BitModel.Builder.generated_eq
#print axioms PlanarHgas.BitModel.denseQuery_fp

-- FPGenRel.lean
#print axioms PlanarHgas.BitModel.Builder.tab_cons
#print axioms PlanarHgas.BitModel.Builder.sum_cons
#print axioms PlanarHgas.BitModel.Builder.send_sum
#print axioms PlanarHgas.BitModel.Builder.Agrees.cons
#print axioms PlanarHgas.BitModel.Builder.send_table
#print axioms PlanarHgas.BitModel.Builder.send_read

-- FPGenShape.lean
#print axioms PlanarHgas.BitModel.Builder.indices_fp
#print axioms PlanarHgas.BitModel.Builder.shape_fp
#print axioms PlanarHgas.BitModel.Builder.int_build
#print axioms PlanarHgas.BitModel.Builder.Safe.read
#print axioms PlanarHgas.BitModel.Builder.Safe.neg
#print axioms PlanarHgas.BitModel.Builder.Safe.take
#print axioms PlanarHgas.BitModel.Builder.Build.ifp

-- FPGenSolve.lean
#print axioms PlanarHgas.BitModel.Builder.solve_build
#print axioms PlanarHgas.BitModel.Builder.solve_cons
#print axioms PlanarHgas.BitModel.Builder.send_eliminate
#print axioms PlanarHgas.BitModel.Builder.send_pivot
#print axioms PlanarHgas.BitModel.Builder.send_rhs
#print axioms PlanarHgas.BitModel.Builder.send_redMat
#print axioms PlanarHgas.BitModel.Builder.send_redVec
#print axioms PlanarHgas.BitModel.Builder.send_back
#print axioms PlanarHgas.BitModel.Builder.send_solve

-- FPGenTable.lean
#print axioms PlanarHgas.BitModel.Builder.get_mem
#print axioms PlanarHgas.BitModel.Builder.get_fp
#print axioms PlanarHgas.BitModel.Builder.Safe.get
#print axioms PlanarHgas.BitModel.Builder.pass_with
#print axioms PlanarHgas.BitModel.Builder.tab_build
#print axioms PlanarHgas.BitModel.Builder.sum_build

-- FPGenerator.lean
#print axioms PlanarHgas.BitModel.Builder.Safe.id
#print axioms PlanarHgas.BitModel.Builder.Safe.comp
#print axioms PlanarHgas.BitModel.Builder.Safe.pair
#print axioms PlanarHgas.BitModel.Builder.Safe.fst
#print axioms PlanarHgas.BitModel.Builder.Safe.snd
#print axioms PlanarHgas.BitModel.Builder.Safe.nil
#print axioms PlanarHgas.BitModel.Builder.Safe.unit
#print axioms PlanarHgas.BitModel.Builder.Safe.zero
#print axioms PlanarHgas.BitModel.Builder.Safe.pure
#print axioms PlanarHgas.BitModel.Builder.Build.comp
#print axioms PlanarHgas.BitModel.Builder.Build.bind
#print axioms PlanarHgas.BitModel.Builder.Build.map
#print axioms PlanarHgas.BitModel.Builder.Build.cond

-- FPIndex.lean
#print axioms PlanarHgas.BitModel.FP.getD
#print axioms PlanarHgas.BitModel.FP.nmin
#print axioms PlanarHgas.BitModel.FP.ofFn
#print axioms PlanarHgas.BitModel.zip_ofFn
#print axioms PlanarHgas.BitModel.FP.zipWith

-- FPInstructions.lean
#print axioms PlanarHgas.BitModel.Compiler.raw_length
#print axioms PlanarHgas.BitModel.Compiler.raw_step
#print axioms PlanarHgas.BitModel.Compiler.encode_fp
#print axioms PlanarHgas.BitModel.Compiler.serialize_fp
#print axioms PlanarHgas.BitModel.Compiler.serialize_raw
#print axioms PlanarHgas.BitModel.Compiler.addr_bound
#print axioms PlanarHgas.BitModel.Compiler.raw_bits
#print axioms PlanarHgas.BitModel.FP.snoc

-- FPIntegerRoots.lean
#print axioms PlanarHgas.IntegerRoots.termBits_fp
#print axioms PlanarHgas.IntegerRoots.readTerm_fp
#print axioms PlanarHgas.IntegerRoots.readTerm_termBits
#print axioms PlanarHgas.IntegerRoots.encode_fp
#print axioms PlanarHgas.IntegerRoots.read_fp
#print axioms PlanarHgas.IntegerRoots.read_encode
#print axioms PlanarHgas.IntegerRoots.summand_fp
#print axioms PlanarHgas.IntegerRoots.summand_label
#print axioms PlanarHgas.IntegerRoots.represents_iff
#print axioms PlanarHgas.IntegerRoots.value_iff
#print axioms PlanarHgas.IntegerRoots.convert_fp
#print axioms PlanarHgas.IntegerRoots.convert_spec
#print axioms PlanarHgas.IntegerRoots.reduces_algsum
#print axioms PlanarHgas.IntegerRoots.reduces_hgas

-- FPIntegral.lean
#print axioms PlanarHgas.BitModel.validPair_fp
#print axioms PlanarHgas.BitModel.fieldReduce_fp
#print axioms PlanarHgas.BitModel.integralToGas_fp
#print axioms PlanarHgas.BitModel.intsign_reduces_hgas
#print axioms PlanarHgas.BitModel.intsign_reduces_qhgas
#print axioms PlanarHgas.BitModel.intsign_reduces_type

-- FPIterate.lean
#print axioms PlanarHgas.BitModel.FP.iterate
#print axioms PlanarHgas.BitModel.bits_range
#print axioms PlanarHgas.BitModel.FP.range

-- FPLattice.lean
#print axioms PlanarHgas.BitModel.shortCoeffs_fp
#print axioms PlanarHgas.BitModel.shortCoeffs_eq

-- FPLatticeRound.lean
#print axioms PlanarHgas.BitModel.Relation.rounded_fp
#print axioms PlanarHgas.BitModel.Relation.reconstruct_fp
#print axioms PlanarHgas.BitModel.Relation.integers_fp
#print axioms PlanarHgas.BitModel.Relation.integers_eq
#print axioms PlanarHgas.BitModel.Relation.shortenQ_fp
#print axioms PlanarHgas.BitModel.Relation.shortenQ_eq

-- FPLatticeRun.lean
#print axioms PlanarHgas.BitModel.Relation.advanceRows_fp
#print axioms PlanarHgas.BitModel.Relation.iterate_eq
#print axioms PlanarHgas.BitModel.Relation.runBits_poly
#print axioms PlanarHgas.BitModel.Relation.run_width
#print axioms PlanarHgas.BitModel.Relation.runQ_fp

-- FPLatticeSeek.lean
#print axioms PlanarHgas.BitModel.Relation.test_fp
#print axioms PlanarHgas.BitModel.Relation.exchange_fp
#print axioms PlanarHgas.BitModel.Relation.action_fp
#print axioms PlanarHgas.BitModel.Relation.pick_fp
#print axioms PlanarHgas.BitModel.Relation.update_fp
#print axioms PlanarHgas.BitModel.Relation.updateFrom_cons
#print axioms PlanarHgas.BitModel.Relation.test_eq
#print axioms PlanarHgas.BitModel.Relation.update_eq

-- FPLatticeSize.lean
#print axioms PlanarHgas.BitModel.Relation.stageBits_poly
#print axioms PlanarHgas.BitModel.Relation.integerBits_poly
#print axioms PlanarHgas.BitModel.Relation.encode_bits
#print axioms PlanarHgas.BitModel.Relation.matrix_bits
#print axioms PlanarHgas.BitModel.Relation.sq_bound
#print axioms PlanarHgas.BitModel.Relation.budget_data
#print axioms PlanarHgas.BitModel.Relation.stage_width
#print axioms PlanarHgas.BitModel.Relation.integer_width
#print axioms PlanarHgas.BitModel.Relation.protect_bound
#print axioms PlanarHgas.BitModel.Relation.protect_fp

-- FPLatticeStage.lean
#print axioms PlanarHgas.BitModel.Relation.advance_fp
#print axioms PlanarHgas.BitModel.Relation.stage_fp
#print axioms PlanarHgas.BitModel.Relation.stage_eq
#print axioms PlanarHgas.BitModel.Relation.residual_fp
#print axioms PlanarHgas.BitModel.Relation.residual_eq

-- FPLatticeVectors.lean
#print axioms PlanarHgas.BitModel.Relation.encode_length
#print axioms PlanarHgas.BitModel.Relation.matrix_length
#print axioms PlanarHgas.BitModel.Relation.dotQ_fp
#print axioms PlanarHgas.BitModel.Relation.quotient_fp
#print axioms PlanarHgas.BitModel.Relation.projected_fp
#print axioms PlanarHgas.BitModel.Relation.dotQ_eq
#print axioms PlanarHgas.BitModel.Relation.quotient_eq
#print axioms PlanarHgas.BitModel.Relation.projected_eq
#print axioms PlanarHgas.BitModel.Relation.weighted_fp
#print axioms PlanarHgas.BitModel.Relation.difference_fp
#print axioms PlanarHgas.BitModel.Relation.atPos_eq
#print axioms PlanarHgas.BitModel.Relation.weighted_eq
#print axioms PlanarHgas.BitModel.Relation.difference_eq

-- FPList.lean
#print axioms PlanarHgas.BitModel.bits_reverse
#print axioms PlanarHgas.BitModel.reverse_fp
#print axioms PlanarHgas.BitModel.FP.reverse
#print axioms PlanarHgas.BitModel.FP.foldl
#print axioms PlanarHgas.BitModel.FP.flatMap
#print axioms PlanarHgas.BitModel.FP.filter
#print axioms PlanarHgas.BitModel.FP.attachInput
#print axioms PlanarHgas.BitModel.FP.mapWith
#print axioms PlanarHgas.BitModel.FP.getElem?

-- FPLogic.lean
#print axioms PlanarHgas.BitModel.FP.not
#print axioms PlanarHgas.BitModel.FP.or
#print axioms PlanarHgas.BitModel.FP.odd
#print axioms PlanarHgas.BitModel.Reduces.refl
#print axioms PlanarHgas.BitModel.Reduces.trans
#print axioms PlanarHgas.BitModel.Reduces.inP
#print axioms PlanarHgas.BitModel.RunsInP.not

-- FPMod.lean
#print axioms PlanarHgas.BitModel.FP.reduceLeft
#print axioms PlanarHgas.BitModel.ModEval.append_fp
#print axioms PlanarHgas.BitModel.ModEval.mod_bits
#print axioms PlanarHgas.BitModel.ModEval.run_bits
#print axioms PlanarHgas.BitModel.ModEval.run_fp
#print axioms PlanarHgas.BitModel.ModEval.run_eq
#print axioms PlanarHgas.BitModel.ModEval.result_fp
#print axioms PlanarHgas.BitModel.ModEval.result_eq

-- FPNumbers.lean
#print axioms PlanarHgas.BitModel.FP.intBlocks
#print axioms PlanarHgas.BitModel.FP.readInts
#print axioms PlanarHgas.BitModel.FP.ratBlocks
#print axioms PlanarHgas.BitModel.FP.readRats

-- FPPack.lean
#print axioms PlanarHgas.BitModel.blocks_width
#print axioms PlanarHgas.BitModel.frame_fp
#print axioms PlanarHgas.BitModel.pack_fp
#print axioms PlanarHgas.BitModel.unpack_fp

-- FPPair.lean
#print axioms PlanarHgas.BitModel.length_fp
#print axioms PlanarHgas.BitModel.FP.length
#print axioms PlanarHgas.BitModel.splitAt_fp
#print axioms PlanarHgas.BitModel.FP.take
#print axioms PlanarHgas.BitModel.FP.drop
#print axioms PlanarHgas.BitModel.pairBits_fp
#print axioms PlanarHgas.BitModel.readPair_fp

-- FPPosSLP.lean
#print axioms PlanarHgas.BitModel.signProgram_fp
#print axioms PlanarHgas.BitModel.integralToProgram_fp
#print axioms PlanarHgas.BitModel.gasToProgram_fp
#print axioms PlanarHgas.BitModel.intsign_reduces_posSLP
#print axioms PlanarHgas.BitModel.hgas_reduces_posSLP
#print axioms PlanarHgas.BitModel.algsum_reduces_posSLP
#print axioms PlanarHgas.BitModel.ssr_reduces_posSLP

-- FPPositiveRoots.lean
#print axioms PlanarHgas.PositiveIsolation.height_fp
#print axioms PlanarHgas.PositiveIsolation.step_fp
#print axioms PlanarHgas.PositiveIsolation.finalCell_fp
#print axioms PlanarHgas.PositiveIsolation.interval_fp
#print axioms PlanarHgas.PositiveIsolation.summand_fp
#print axioms PlanarHgas.PositiveIsolation.labels_fp
#print axioms PlanarHgas.PositiveIsolation.labels_spec

-- FPPrecision.lean
#print axioms PlanarHgas.BitModel.Small.sigma
#print axioms PlanarHgas.BitModel.Small.residue
#print axioms PlanarHgas.BitModel.Small.scaleBits
#print axioms PlanarHgas.BitModel.Small.separation
#print axioms PlanarHgas.BitModel.Small.steps

-- FPQuasi.lean
#print axioms PlanarHgas.BitModel.writeQuasi_fp
#print axioms PlanarHgas.BitModel.gasToQuasi_fp
#print axioms PlanarHgas.BitModel.hgas_reduces_qhgas
#print axioms PlanarHgas.BitModel.inflateLists_fp
#print axioms PlanarHgas.BitModel.gasToType_fp

-- FPRatStep.lean
#print axioms PlanarHgas.BitModel.Compiler.expand_spec
#print axioms PlanarHgas.BitModel.Compiler.expand_fp
#print axioms PlanarHgas.BitModel.Compiler.lookup_fp
#print axioms PlanarHgas.BitModel.Compiler.pass_fp

-- FPRawQuery.lean
#print axioms PlanarHgas.BitModel.Compiler.squareList_fp
#print axioms PlanarHgas.BitModel.Compiler.squareList_eq
#print axioms PlanarHgas.BitModel.Compiler.orient_eq
#print axioms PlanarHgas.BitModel.Compiler.orient_fp
#print axioms PlanarHgas.BitModel.Compiler.threshold_fp
#print axioms PlanarHgas.BitModel.Compiler.threshold_eq
#print axioms PlanarHgas.BitModel.Compiler.finish_fp
#print axioms PlanarHgas.BitModel.Compiler.query_eq

-- FPRayFaces.lean
#print axioms PlanarHgas.BitModel.face_fp
#print axioms PlanarHgas.BitModel.faces_fp
#print axioms PlanarHgas.BitModel.faces_arrays
#print axioms PlanarHgas.BitModel.reverse_array
#print axioms PlanarHgas.BitModel.stabilityFaces_fp
#print axioms PlanarHgas.BitModel.stabilityFaces_arrays
#print axioms PlanarHgas.BitModel.invariant_hls_inP

-- FPRayJet.lean
#print axioms PlanarHgas.BitModel.derivative_length
#print axioms PlanarHgas.BitModel.jet_box
#print axioms PlanarHgas.BitModel.jetStep_fp
#print axioms PlanarHgas.BitModel.jet_iterate
#print axioms PlanarHgas.BitModel.squares_box
#print axioms PlanarHgas.BitModel.FP.degree
#print axioms PlanarHgas.BitModel.FP.jet

-- FPReadBound.lean
#print axioms PlanarHgas.BitModel.gate_count_le
#print axioms PlanarHgas.BitModel.gateCount_fp

-- FPReadGate.lean
#print axioms PlanarHgas.BitModel.readOp_fp
#print axioms PlanarHgas.BitModel.three_fp
#print axioms PlanarHgas.BitModel.decodeGate_fp
#print axioms PlanarHgas.BitModel.decodeList_fp

-- FPReadProgram.lean
#print axioms PlanarHgas.BitModel.checkedGate_fp
#print axioms PlanarHgas.BitModel.checked_size
#print axioms PlanarHgas.BitModel.checkedGate_eq
#print axioms PlanarHgas.BitModel.readListing_fp
#print axioms PlanarHgas.BitModel.readListing_eq
#print axioms PlanarHgas.BitModel.readProgram_fp

-- FPReal.lean
#print axioms PlanarHgas.BitModel.encode_fp
#print axioms PlanarHgas.BitModel.gasSentence_fp
#print axioms PlanarHgas.BitModel.hlsSentence_fp
#print axioms PlanarHgas.BitModel.real_both
#print axioms PlanarHgas.BitModel.hgas_real
#print axioms PlanarHgas.BitModel.hls_real

-- FPReverse.lean
#print axioms PlanarHgas.BitModel.Small.sepBits
#print axioms PlanarHgas.BitModel.approxIm_fp
#print axioms PlanarHgas.BitModel.Small.polePrecision
#print axioms PlanarHgas.BitModel.FP.residueTerms
#print axioms PlanarHgas.BitModel.FP.simpleTerms
#print axioms PlanarHgas.BitModel.integralTerms_fp
#print axioms PlanarHgas.BitModel.integralToAlg_fp
#print axioms PlanarHgas.BitModel.gasToAlg_fp
#print axioms PlanarHgas.BitModel.intsign_reduces_algsum
#print axioms PlanarHgas.BitModel.hgas_reduces_algsum
#print axioms PlanarHgas.BitModel.algsum_inP_iff_intsign
#print axioms PlanarHgas.BitModel.hgas_inP_iff_algsum

-- FPReverseBoxes.lean
#print axioms PlanarHgas.BitModel.list_bits_bound
#print axioms PlanarHgas.BitModel.FP.filterWith
#print axioms PlanarHgas.BitModel.close_fp
#print axioms PlanarHgas.BitModel.cluster_fp
#print axioms PlanarHgas.BitModel.children_fp
#print axioms PlanarHgas.BitModel.Small.maximum
#print axioms PlanarHgas.BitModel.Small.enlarge
#print axioms PlanarHgas.BitModel.outer_fp
#print axioms PlanarHgas.BitModel.FP.boxesAt
#print axioms PlanarHgas.BitModel.FP.poleSamples

-- FPReversePowers.lean
#print axioms PlanarHgas.BitModel.FP.residuePower
#print axioms PlanarHgas.BitModel.Small.factorial
#print axioms PlanarHgas.BitModel.Small.choose
#print axioms PlanarHgas.BitModel.rationalSum_fp
#print axioms PlanarHgas.BitModel.Small.sumRange
#print axioms PlanarHgas.BitModel.FP.residuePowers
#print axioms PlanarHgas.BitModel.TermFP.differences

-- FPReverseSolve.lean
#print axioms PlanarHgas.BitModel.FP.residueRep

-- FPReverseTaylor.lean
#print axioms PlanarHgas.BitModel.Small.compFP
#print axioms PlanarHgas.BitModel.Small.cap
#print axioms PlanarHgas.BitModel.Small.denseDeg
#print axioms PlanarHgas.BitModel.Small.emit
#print axioms PlanarHgas.BitModel.Small.rangeList
#print axioms PlanarHgas.BitModel.FP.qsquare
#print axioms PlanarHgas.BitModel.FP.qpow
#print axioms PlanarHgas.BitModel.FP.anyTrue
#print axioms PlanarHgas.BitModel.FP.anyWith
#print axioms PlanarHgas.BitModel.expansion_fp
#print axioms PlanarHgas.BitModel.norm2_fp
#print axioms PlanarHgas.BitModel.term_fp
#print axioms PlanarHgas.BitModel.keep_fp

-- FPReverseVieta.lean
#print axioms PlanarHgas.BitModel.TermFP.vieta
#print axioms PlanarHgas.BitModel.FP.residueMonic
#print axioms PlanarHgas.BitModel.FP.residueList

-- FPScalar.lean
#print axioms PlanarHgas.BitModel.bits_bool
#print axioms PlanarHgas.BitModel.bits_nat
#print axioms PlanarHgas.BitModel.bits_int
#print axioms PlanarHgas.BitModel.bits_rat
#print axioms PlanarHgas.BitModel.sized_bits
#print axioms PlanarHgas.BitModel.bits_sized
#print axioms PlanarHgas.BitModel.FP.signed
#print axioms PlanarHgas.BitModel.FP.sign
#print axioms PlanarHgas.BitModel.FP.natAbs
#print axioms PlanarHgas.BitModel.FP.incl
#print axioms PlanarHgas.BitModel.FP.iadd
#print axioms PlanarHgas.BitModel.FP.isub
#print axioms PlanarHgas.BitModel.FP.ineg
#print axioms PlanarHgas.BitModel.FP.imul
#print axioms PlanarHgas.BitModel.FP.idiv
#print axioms PlanarHgas.BitModel.FP.imod
#print axioms PlanarHgas.BitModel.FP.ilt
#print axioms PlanarHgas.BitModel.FP.ile
#print axioms PlanarHgas.BitModel.FP.ieq
#print axioms PlanarHgas.BitModel.FP.toNat
#print axioms PlanarHgas.BitModel.FP.num
#print axioms PlanarHgas.BitModel.FP.den
#print axioms PlanarHgas.BitModel.FP.qadd
#print axioms PlanarHgas.BitModel.FP.qmul
#print axioms PlanarHgas.BitModel.FP.qdiv
#print axioms PlanarHgas.BitModel.FP.qneg
#print axioms PlanarHgas.BitModel.FP.qsub
#print axioms PlanarHgas.BitModel.FP.qinv
#print axioms PlanarHgas.BitModel.FP.qlt
#print axioms PlanarHgas.BitModel.FP.qle
#print axioms PlanarHgas.BitModel.FP.qeq
#print axioms PlanarHgas.BitModel.FP.toInt
#print axioms PlanarHgas.BitModel.FP.toRat
#print axioms PlanarHgas.BitModel.FP.nadd
#print axioms PlanarHgas.BitModel.FP.nsub
#print axioms PlanarHgas.BitModel.FP.nmul
#print axioms PlanarHgas.BitModel.FP.ndiv
#print axioms PlanarHgas.BitModel.FP.nmod
#print axioms PlanarHgas.BitModel.FP.nlt
#print axioms PlanarHgas.BitModel.FP.nle
#print axioms PlanarHgas.BitModel.FP.neq
#print axioms PlanarHgas.BitModel.FP.magnitude
#print axioms PlanarHgas.BitModel.FP.natWord
#print axioms PlanarHgas.BitModel.FP.intWord
#print axioms PlanarHgas.BitModel.FP.readNat
#print axioms PlanarHgas.BitModel.FP.readInt
#print axioms PlanarHgas.BitModel.FP.readRat

-- FPSigned.lean
#print axioms PlanarHgas.BitModel.ssrToAlg_fp
#print axioms PlanarHgas.BitModel.ssr_reduces

-- FPSingularBits.lean
#print axioms PlanarHgas.SingularComparison.rectangular_columns
#print axioms PlanarHgas.SingularComparison.of_rectangular
#print axioms PlanarHgas.SingularComparison.rectangular_fp
#print axioms PlanarHgas.SingularComparison.read_encode
#print axioms PlanarHgas.SingularComparison.read_fp
#print axioms PlanarHgas.SingularComparison.encode_fp
#print axioms PlanarHgas.SingularComparison.convert_fp
#print axioms PlanarHgas.SingularComparison.convert_spec
#print axioms PlanarHgas.SingularComparison.below_encode
#print axioms PlanarHgas.SingularComparison.reduces_algsum
#print axioms PlanarHgas.SingularComparison.reduces_hgas

-- FPSingularCore.lean
#print axioms PlanarHgas.SingularComparison.gram_columns
#print axioms PlanarHgas.SingularComparison.gram_fp
#print axioms PlanarHgas.SingularComparison.squareArg_spec
#print axioms PlanarHgas.SingularComparison.squareArg_fp
#print axioms PlanarHgas.SingularComparison.coefficients_fp
#print axioms PlanarHgas.SingularComparison.coefficients_spec
#print axioms PlanarHgas.SingularComparison.output_fp
#print axioms PlanarHgas.SingularComparison.output_spec

-- FPSpin.lean
#print axioms PlanarHgas.BitModel.slot_fp
#print axioms PlanarHgas.BitModel.orientation_fp
#print axioms PlanarHgas.BitModel.numerator_fp
#print axioms PlanarHgas.BitModel.spinLists_fp
#print axioms PlanarHgas.BitModel.spinLists_spec
#print axioms PlanarHgas.BitModel.asRat_fp
#print axioms PlanarHgas.BitModel.build_fp
#print axioms PlanarHgas.BitModel.builtField_fp

-- FPSquareRoot.lean
#print axioms PlanarHgas.BitModel.readSsrTerms_fp
#print axioms PlanarHgas.BitModel.readSsr_fp
#print axioms PlanarHgas.BitModel.sqrtSummand_fp
#print axioms PlanarHgas.BitModel.FP.all
#print axioms PlanarHgas.BitModel.radicands_fp

-- FPTable.lean
#print axioms PlanarHgas.BitModel.squares_fp
#print axioms PlanarHgas.BitModel.tableRadix_fp
#print axioms PlanarHgas.BitModel.tableLength_fp
#print axioms PlanarHgas.BitModel.padded_length_fp
#print axioms PlanarHgas.BitModel.readEntry_fp
#print axioms PlanarHgas.BitModel.readEntry_eq
#print axioms PlanarHgas.BitModel.readSafe_eq
#print axioms PlanarHgas.BitModel.padded_get_fp
#print axioms PlanarHgas.BitModel.posSLP_CH

-- FPTrace.lean
#print axioms PlanarHgas.BitModel.firstCoefficients
#print axioms PlanarHgas.BitModel.recover_fp
#print axioms PlanarHgas.BitModel.traceRows_fp
#print axioms PlanarHgas.BitModel.isZero_fp
#print axioms PlanarHgas.BitModel.algZero_fp
#print axioms PlanarHgas.BitModel.algZero_inP
#print axioms PlanarHgas.BitModel.integralZero_inP
#print axioms PlanarHgas.BitModel.decideCentre_fp
#print axioms PlanarHgas.BitModel.centre_inP
#print axioms PlanarHgas.BitModel.algToHls_fp
#print axioms PlanarHgas.BitModel.hlsToAlg_fp
#print axioms PlanarHgas.BitModel.hls_reduces_algsum
#print axioms PlanarHgas.BitModel.algsum_reduces_hls
#print axioms PlanarHgas.BitModel.hls_reduces_hgas
#print axioms PlanarHgas.BitModel.hgas_reduces_hls
#print axioms PlanarHgas.BitModel.hls_inP_iff_algsum
#print axioms PlanarHgas.BitModel.hls_inP_iff_hgas

-- FPTraceLattice.lean
#print axioms PlanarHgas.BitModel.Relation.relationMatrix_fp
#print axioms PlanarHgas.BitModel.Relation.relationMatrix_eq
#print axioms PlanarHgas.BitModel.Relation.decodeRow_fp
#print axioms PlanarHgas.BitModel.Relation.decodeRow_eq

-- FPTraceProduct.lean
#print axioms PlanarHgas.BitModel.FP.rootPower
#print axioms PlanarHgas.BitModel.FP.productMonic
#print axioms PlanarHgas.BitModel.FP.productList
#print axioms PlanarHgas.BitModel.FP.intervalForProduct
#print axioms PlanarHgas.BitModel.FP.productLabel

-- FPTraceRows.lean
#print axioms PlanarHgas.BitModel.FP.allWith
#print axioms PlanarHgas.BitModel.FirstCoefficients.pairEval_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.traceRows_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.isZero_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.algZero_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.algZero_inP
#print axioms PlanarHgas.BitModel.FirstCoefficients.integralZero_inP
#print axioms PlanarHgas.BitModel.FirstCoefficients.decideCentre_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.centre_inP

-- FPTraceSearch.lean
#print axioms PlanarHgas.BitModel.Small.testBits
#print axioms PlanarHgas.BitModel.Small.searchBits
#print axioms PlanarHgas.BitModel.FirstCoefficients.candidate_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.trial_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.recover_fp
#print axioms PlanarHgas.BitModel.listMean_fp

-- FPTraceStability.lean
#print axioms PlanarHgas.BitModel.FirstCoefficients.algToHls_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.hlsToAlg_fp
#print axioms PlanarHgas.BitModel.FirstCoefficients.hls_reduces_algsum
#print axioms PlanarHgas.BitModel.FirstCoefficients.algsum_reduces_hls

-- FPTraceWeights.lean
#print axioms PlanarHgas.BitModel.round_rat_fp
#print axioms PlanarHgas.BitModel.Small.coarse
#print axioms PlanarHgas.BitModel.FP.approx
#print axioms PlanarHgas.BitModel.Small.qtwo
#print axioms PlanarHgas.BitModel.FP.pairMid
#print axioms PlanarHgas.BitModel.Small.weightBits
#print axioms PlanarHgas.BitModel.FP.weights

-- FPUnary.lean
#print axioms PlanarHgas.BitModel.Small.const
#print axioms PlanarHgas.BitModel.Small.add
#print axioms PlanarHgas.BitModel.Small.sub
#print axioms PlanarHgas.BitModel.Small.mul
#print axioms PlanarHgas.BitModel.clog_size
#print axioms PlanarHgas.BitModel.FP.size
#print axioms PlanarHgas.BitModel.FP.clog
#print axioms PlanarHgas.BitModel.Small.clog
#print axioms PlanarHgas.BitModel.Small.unary
#print axioms PlanarHgas.BitModel.Small.powTwo

-- FPWeak.lean
#print axioms PlanarHgas.BitModel.complement_fp
#print axioms PlanarHgas.BitModel.complement_eq
#print axioms PlanarHgas.BitModel.weakProgram_fp
#print axioms PlanarHgas.BitModel.weakChart_fp
#print axioms PlanarHgas.BitModel.weakChart_arrays
#print axioms PlanarHgas.BitModel.hlsToProgram_fp
#print axioms PlanarHgas.BitModel.hls_reduces_posSLP

-- FPWeighted.lean
#print axioms PlanarHgas.BitModel.evenWeight_fp
#print axioms PlanarHgas.BitModel.answerField_fp
#print axioms PlanarHgas.BitModel.weightedToGas_fp
#print axioms PlanarHgas.BitModel.processQuasi_fp
#print axioms PlanarHgas.BitModel.quasiToGas_fp
#print axioms PlanarHgas.BitModel.qhgas_reduces_hgas
#print axioms PlanarHgas.BitModel.evenQuasi_fp
#print axioms PlanarHgas.BitModel.even_quasi_inP
#print axioms PlanarHgas.BitModel.qhgas_reduces_algsum
#print axioms PlanarHgas.BitModel.qhgas_reduces_posSLP
#print axioms PlanarHgas.BitModel.qhgas_inP_iff_hgas
#print axioms PlanarHgas.BitModel.qhgas_inP_iff_algsum
#print axioms PlanarHgas.BitModel.typeToAlg_fp
#print axioms PlanarHgas.BitModel.type_reduces_algsum
#print axioms PlanarHgas.BitModel.type_inP_iff_algsum

-- FPWeightedChart.lean
#print axioms PlanarHgas.BitModel.signPow_fp
#print axioms PlanarHgas.BitModel.scaled_fp
#print axioms PlanarHgas.BitModel.sumPoly_fp
#print axioms PlanarHgas.BitModel.monomialList_fp
#print axioms PlanarHgas.BitModel.chartBounded_fp
#print axioms PlanarHgas.BitModel.chartBounded_eq
#print axioms PlanarHgas.BitModel.FP.atPoint
#print axioms PlanarHgas.BitModel.FP.axis

-- FPWeightedForm.lean
#print axioms PlanarHgas.BitModel.positions_fp
#print axioms PlanarHgas.BitModel.fromList_fp
#print axioms PlanarHgas.BitModel.first_fp
#print axioms PlanarHgas.BitModel.second_fp
#print axioms PlanarHgas.BitModel.FP.times
#print axioms PlanarHgas.BitModel.FP.joinForms
#print axioms PlanarHgas.BitModel.weightP_fp
#print axioms PlanarHgas.BitModel.weightQ_fp
#print axioms PlanarHgas.BitModel.angularForm_fp
#print axioms PlanarHgas.BitModel.radialForm_fp

-- FPWeightedInput.lean
#print axioms PlanarHgas.BitModel.data_unpack
#print axioms PlanarHgas.BitModel.leftCount_fp
#print axioms PlanarHgas.BitModel.rightCount_fp
#print axioms PlanarHgas.BitModel.validWeight_fp
#print axioms PlanarHgas.BitModel.splitQuasi_fp
#print axioms PlanarHgas.BitModel.firstThree_fp
#print axioms PlanarHgas.BitModel.readQuasi_fp

-- FPWeightedTests.lean
#print axioms PlanarHgas.BitModel.FP.allFixed
#print axioms PlanarHgas.BitModel.legal_fp
#print axioms PlanarHgas.BitModel.legal_valid
#print axioms PlanarHgas.BitModel.cap_fp
#print axioms PlanarHgas.BitModel.charts_fp
#print axioms PlanarHgas.BitModel.tests_fp
#print axioms PlanarHgas.BitModel.rotates_fp
#print axioms PlanarHgas.BitModel.goodRays_fp
#print axioms PlanarHgas.BitModel.weightedDegree_fp
#print axioms PlanarHgas.BitModel.output_fp

-- FactorChart.lean
#print axioms PlanarHgas.angular_ne_zero_of_chart
#print axioms PlanarHgas.rotating_gas_iff_factor
#print axioms PlanarHgas.unit_coordinates
#print axioms PlanarHgas.dense_gas_iff_factor

-- FactorHeight.lean
#print axioms PlanarHgas.FactorHeight.landau_complex
#print axioms PlanarHgas.FactorHeight.landau
#print axioms PlanarHgas.FactorHeight.primitive_dvd
#print axioms PlanarHgas.FactorHeight.mahler_le_of_dvd
#print axioms PlanarHgas.FactorHeight.mahler_le_of_primitive
#print axioms PlanarHgas.FactorHeight.coeff_le_mahler
#print axioms PlanarHgas.FactorHeight.bits_of_mahler
#print axioms PlanarHgas.FactorHeight.factor_bits

-- FactorHeightCramer.lean
#print axioms PlanarHgas.FactorHeight.det_bits
#print axioms PlanarHgas.FactorHeight.system_bits

-- FactorHeightEntries.lean
#print axioms PlanarHgas.FactorHeight.column_bits
#print axioms PlanarHgas.FactorHeight.rhs_bits

-- FactorHeightHermite.lean
#print axioms PlanarHgas.FactorHeight.primitive_of_monic
#print axioms PlanarHgas.FactorHeight.monic_divisor_bits
#print axioms PlanarHgas.FactorHeight.hermite_factor_bits
#print axioms PlanarHgas.FactorHeight.gcd_quotient_dvd_iff
#print axioms PlanarHgas.FactorHeight.gcd_quotient_separable
#print axioms PlanarHgas.FactorHeight.hermite_denominator

-- FactorHeightInput.lean
#print axioms PlanarHgas.FactorHeight.integral_factors
#print axioms PlanarHgas.FactorHeight.reduce_integer_bits
#print axioms PlanarHgas.IntegralInput.hermite_bits

-- FactorHeightPrograms.lean
#print axioms PlanarHgas.FactorHeight.reducedBits_eq
#print axioms PlanarHgas.Newton.queryCost_mono
#print axioms PlanarHgas.Newton.integral_programs_bits

-- FactorHeightSquarefree.lean
#print axioms PlanarHgas.FactorHeight.primitive_associate
#print axioms PlanarHgas.FactorHeight.exists_squarefree_part
#print axioms PlanarHgas.FactorHeight.SquarefreePart.squarefree
#print axioms PlanarHgas.FactorHeight.SquarefreePart.dvd_of_cover
#print axioms PlanarHgas.FactorHeight.SquarefreePart.associated
#print axioms PlanarHgas.FactorHeight.SquarefreePart.separable_map
#print axioms PlanarHgas.FactorHeight.SquarefreePart.same_roots
#print axioms PlanarHgas.FactorHeight.SquarefreePart.degree_le
#print axioms PlanarHgas.FactorHeight.SquarefreePart.coeff_bits
#print axioms PlanarHgas.FactorHeight.exists_squarefree_part_bits

-- FactorHeightSystem.lean
#print axioms PlanarHgas.FactorHeight.coeff_pack
#print axioms PlanarHgas.FactorHeight.degree_pack
#print axioms PlanarHgas.FactorHeight.pack_coeff
#print axioms PlanarHgas.FactorHeight.coeff_of_pack_zero
#print axioms PlanarHgas.FactorHeight.pack_scaled
#print axioms PlanarHgas.FactorHeight.pack_bits
#print axioms PlanarHgas.FactorHeight.clear_reduced_numerator

-- FactorResidue.lean
#print axioms PlanarHgas.factor_top_residue
#print axioms PlanarHgas.factor_no_real_zeros
#print axioms PlanarHgas.factor_integral
#print axioms PlanarHgas.factor_integral_sign

-- FactorTests.lean
#print axioms PlanarHgas.factor_tests
#print axioms PlanarHgas.rotating_not_gas_factor

-- Factorization.lean
#print axioms PlanarHgas.coeffConj_real
#print axioms PlanarHgas.coeffConj_twice
#print axioms PlanarHgas.coeffConj_degree
#print axioms PlanarHgas.coeffConj_roots
#print axioms PlanarHgas.coeffConj_lower
#print axioms PlanarHgas.upper_factor
#print axioms PlanarHgas.upper_factor_coprime
#print axioms PlanarHgas.factor_left_unique
#print axioms PlanarHgas.factor_numerator
#print axioms PlanarHgas.factor_top_pure_imaginary
#print axioms PlanarHgas.factor_certificate

-- FixedDegree.lean
#print axioms PlanarHgas.stable_iff_det_pos
#print axioms PlanarHgas.threshold_stability
#print axioms PlanarHgas.spacing_bound
#print axioms PlanarHgas.majority_stability
#print axioms PlanarHgas.equilibriumLine_of_even_stable
#print axioms PlanarHgas.dense_even_not_gas
#print axioms PlanarHgas.majority_gas
#print axioms PlanarHgas.majority_lyapunov

-- FixedField.lean
#print axioms PlanarHgas.FixedField.slot_lt
#print axioms PlanarHgas.FixedField.hgas_of_read
#print axioms PlanarHgas.FixedField.width_of_size
#print axioms PlanarHgas.FixedField.magnitude_bits
#print axioms PlanarHgas.FixedField.integer_of_digits
#print axioms PlanarHgas.FixedField.read_of_digits

-- Gap.lean
#print axioms PlanarHgas.BitModel.FP.gap
#print axioms PlanarHgas.BitModel.Gap.comp
#print axioms PlanarHgas.BitModel.Gap.congr
#print axioms PlanarHgas.BitModel.Gap.mulFP
#print axioms PlanarHgas.BitModel.FP.mulGap
#print axioms PlanarHgas.BitModel.block_sum
#print axioms PlanarHgas.BitModel.paired_sum
#print axioms PlanarHgas.BitModel.Gap.mul
#print axioms PlanarHgas.BitModel.Small.input
#print axioms PlanarHgas.BitModel.bounded_columns
#print axioms PlanarHgas.BitModel.sum_pad
#print axioms PlanarHgas.BitModel.Gap.sum
#print axioms PlanarHgas.BitModel.Gap.neg
#print axioms PlanarHgas.BitModel.Gap.add

-- GasFamily.lean
#print axioms PlanarHgas.gasFactor_pos
#print axioms PlanarHgas.gasFactor_homogeneous
#print axioms PlanarHgas.gasFactor_smooth
#print axioms PlanarHgas.gas_family_iff
#print axioms PlanarHgas.threshold_gas

-- GasInput.lean
#print axioms PlanarHgas.GasInput.chart_list
#print axioms PlanarHgas.GasInput.radialList_eq
#print axioms PlanarHgas.GasInput.angularList_eq
#print axioms PlanarHgas.GasInput.vertical_eq
#print axioms PlanarHgas.GasInput.hasRay_spec
#print axioms PlanarHgas.GasInput.raysAttract_spec

-- GasIntegralSize.lean
#print axioms PlanarHgas.GasInput.readField_widths
#print axioms PlanarHgas.GasInput.common_le_widths
#print axioms PlanarHgas.GasInput.clear_size
#print axioms PlanarHgas.GasInput.clearPair_size
#print axioms PlanarHgas.GasInput.rotatingPair_size
#print axioms PlanarHgas.GasInput.reduce_size
#print axioms PlanarHgas.BitWords.gasToIntegral_length

-- GasReduction.lean
#print axioms PlanarHgas.GasInput.quadratic
#print axioms PlanarHgas.GasInput.fixed_spec
#print axioms PlanarHgas.GasInput.rotating_spec
#print axioms PlanarHgas.GasInput.reduce_spec

-- HermiteBack.lean
#print axioms PlanarHgas.DenseRat.Binary.Program.pop_fp
#print axioms PlanarHgas.DenseRat.Binary.pop_eq
#print axioms PlanarHgas.DenseRat.Binary.Program.solve_fp

-- HermiteBitModel.lean
#print axioms PlanarHgas.DenseRat.Binary.boundedGcd_eq
#print axioms PlanarHgas.DenseRat.Binary.normalization
#print axioms PlanarHgas.DenseRat.Binary.scalarCost_mono
#print axioms PlanarHgas.DenseRat.Binary.Box.width_le
#print axioms PlanarHgas.DenseRat.Binary.width_box
#print axioms PlanarHgas.DenseRat.Binary.Box.mono
#print axioms PlanarHgas.DenseRat.Binary.Box.nil
#print axioms PlanarHgas.DenseRat.Binary.Box.data
#print axioms PlanarHgas.DenseRat.Binary.Box.trim
#print axioms PlanarHgas.DenseRat.Binary.Box.lead
#print axioms PlanarHgas.DenseRat.Binary.Box.add
#print axioms PlanarHgas.DenseRat.Binary.Box.neg
#print axioms PlanarHgas.DenseRat.Binary.Box.sub
#print axioms PlanarHgas.DenseRat.Binary.Box.scale
#print axioms PlanarHgas.DenseRat.Binary.growth_mono
#print axioms PlanarHgas.DenseRat.Binary.le_growth
#print axioms PlanarHgas.DenseRat.Binary.Box.mul
#print axioms PlanarHgas.DenseRat.Binary.Box.deriv
#print axioms PlanarHgas.DenseRat.Binary.listCost_mono
#print axioms PlanarHgas.DenseRat.Binary.visit_le
#print axioms PlanarHgas.DenseRat.Binary.Box.shift
#print axioms PlanarHgas.DenseRat.Binary.Box.singleton
#print axioms PlanarHgas.DenseRat.Binary.Box.grow
#print axioms PlanarHgas.DenseRat.Binary.Box.sub_grow
#print axioms PlanarHgas.DenseRat.Binary.Box.add_grow
#print axioms PlanarHgas.DenseRat.Binary.Box.scale_grow

-- HermiteClearCost.lean
#print axioms PlanarHgas.DenseRat.Binary.widths_le
#print axioms PlanarHgas.DenseRat.Binary.widths_pair
#print axioms PlanarHgas.DenseRat.Binary.partial_size
#print axioms PlanarHgas.DenseRat.Binary.wordCost_mono
#print axioms PlanarHgas.DenseRat.Binary.clearCharge_bound
#print axioms PlanarHgas.DenseRat.Binary.encoded_limit
#print axioms PlanarHgas.DenseRat.Binary.finishRun_eq
#print axioms PlanarHgas.DenseRat.Binary.finishRun_bound

-- HermiteDivision.lean
#print axioms PlanarHgas.DenseRat.Binary.division_rem
#print axioms PlanarHgas.DenseRat.Binary.division_quot
#print axioms PlanarHgas.DenseRat.Binary.division_bound

-- HermiteFP.lean
#print axioms PlanarHgas.DenseRat.Binary.gcd_program
#print axioms PlanarHgas.DenseRat.Binary.hermite_fp
#print axioms PlanarHgas.DenseRat.Binary.runWord_fp
#print axioms PlanarHgas.DenseRat.Binary.hermite_binary

-- HermiteFinishCost.lean
#print axioms PlanarHgas.DenseRat.Binary.primitiveRun_eq
#print axioms PlanarHgas.DenseRat.Binary.primitiveRun_bound
#print axioms PlanarHgas.DenseRat.Binary.reducedRun_eq
#print axioms PlanarHgas.DenseRat.Binary.reducedRun_bound

-- HermiteGcd.lean
#print axioms PlanarHgas.DenseRat.Binary.commonFactor_eq
#print axioms PlanarHgas.DenseRat.Binary.commonFactor_bound

-- HermiteInput.lean
#print axioms PlanarHgas.IntegralInput.hermite

-- HermiteInteger.lean
#print axioms PlanarHgas.Hermite.Reduction.rescale
#print axioms PlanarHgas.Hermite.reduce_integer
#print axioms PlanarHgas.Hermite.Reduction.extend

-- HermiteIntegral.lean
#print axioms PlanarHgas.Hermite.Reduction.hasDerivAt
#print axioms PlanarHgas.Hermite.Reduction.integral_eq

-- HermiteLinear.lean
#print axioms PlanarHgas.Hermite.no_simple_derivative
#print axioms PlanarHgas.Hermite.solve

-- HermiteOperatorCost.lean
#print axioms PlanarHgas.DenseRat.Binary.clearedRun_eq
#print axioms PlanarHgas.DenseRat.Binary.clearedRun_bound
#print axioms PlanarHgas.DenseRat.Binary.operatorRun_eq
#print axioms PlanarHgas.DenseRat.Binary.square_ne
#print axioms PlanarHgas.DenseRat.Binary.operatorRun_cost
#print axioms PlanarHgas.DenseRat.Binary.targetRun_eq
#print axioms PlanarHgas.DenseRat.Binary.targetRun_cost

-- HermitePacking.lean
#print axioms PlanarHgas.DenseRat.Binary.castList_fp
#print axioms PlanarHgas.DenseRat.Binary.runWord_fp_of_hermite

-- HermitePivots.lean
#print axioms PlanarHgas.DenseRat.Binary.pivots_length
#print axioms PlanarHgas.DenseRat.Binary.pivots_path
#print axioms PlanarHgas.DenseRat.Binary.pivots_bits
#print axioms PlanarHgas.DenseRat.Binary.basis_fp
#print axioms PlanarHgas.DenseRat.Binary.Program.push_fp
#print axioms PlanarHgas.DenseRat.Binary.push_eq
#print axioms PlanarHgas.DenseRat.Binary.Program.pivots_fp

-- HermitePolynomial.lean
#print axioms PlanarHgas.DenseRat.Binary.Poly.id
#print axioms PlanarHgas.DenseRat.Binary.Poly.const
#print axioms PlanarHgas.DenseRat.Binary.Poly.add
#print axioms PlanarHgas.DenseRat.Binary.Poly.mul
#print axioms PlanarHgas.DenseRat.Binary.Poly.pow
#print axioms PlanarHgas.DenseRat.Binary.Poly.comp
#print axioms PlanarHgas.DenseRat.Binary.Poly.succ
#print axioms PlanarHgas.DenseRat.Binary.wordCost_poly
#print axioms PlanarHgas.DenseRat.Binary.scalarCost_poly
#print axioms PlanarHgas.DenseRat.Binary.growth_poly
#print axioms PlanarHgas.DenseRat.Binary.visitBound_poly
#print axioms PlanarHgas.DenseRat.Binary.remBits_poly
#print axioms PlanarHgas.DenseRat.Binary.divisionWidth_poly
#print axioms PlanarHgas.DenseRat.Binary.divisionBound_poly
#print axioms PlanarHgas.DenseRat.Binary.gcdWidth_poly
#print axioms PlanarHgas.DenseRat.Binary.gcdBound_poly
#print axioms PlanarHgas.DenseRat.Binary.clearWidth_poly
#print axioms PlanarHgas.DenseRat.Binary.primitiveCost_poly
#print axioms PlanarHgas.DenseRat.Binary.reducedCost_poly
#print axioms PlanarHgas.DenseRat.Binary.residualWidth_poly
#print axioms PlanarHgas.DenseRat.Binary.finishWidth_poly
#print axioms PlanarHgas.DenseRat.Binary.clearSlots_poly
#print axioms PlanarHgas.DenseRat.Binary.encodedLimit_poly
#print axioms PlanarHgas.DenseRat.Binary.finishCost_poly
#print axioms PlanarHgas.DenseRat.Binary.splitWidth_poly
#print axioms PlanarHgas.DenseRat.Binary.eliminationBits_poly
#print axioms PlanarHgas.DenseRat.Binary.systemBits_poly
#print axioms PlanarHgas.DenseRat.Binary.systemWidth_poly
#print axioms PlanarHgas.DenseRat.Binary.hermiteCost_poly
#print axioms PlanarHgas.DenseRat.Binary.hermiteOutput_poly
#print axioms PlanarHgas.DenseRat.Binary.frameCost_poly
#print axioms PlanarHgas.DenseRat.Binary.wordBound_poly
#print axioms PlanarHgas.DenseRat.Binary.hermite_polynomial

-- HermiteProgram.lean
#print axioms PlanarHgas.DenseRat.Binary.DivisionPrograms.repeated_fp
#print axioms PlanarHgas.DenseRat.Binary.DivisionPrograms.part_fp
#print axioms PlanarHgas.DenseRat.Binary.cleared_fp
#print axioms PlanarHgas.DenseRat.Binary.DivisionPrograms.column_fp
#print axioms PlanarHgas.DenseRat.Binary.DivisionPrograms.rhs_fp
#print axioms PlanarHgas.DenseRat.Binary.DivisionPrograms.primitive_fp
#print axioms PlanarHgas.DenseRat.Binary.DivisionPrograms.reduced_fp
#print axioms PlanarHgas.DenseRat.Binary.DivisionPrograms.hermite_fp

-- HermiteProjection.lean
#print axioms PlanarHgas.DenseRat.Binary.factor_fp
#print axioms PlanarHgas.DenseRat.Binary.cancel_fp
#print axioms PlanarHgas.DenseRat.Binary.project_fp

-- HermiteReduction.lean
#print axioms PlanarHgas.Hermite.Reduction.same_roots
#print axioms PlanarHgas.Hermite.Reduction.map
#print axioms PlanarHgas.Hermite.Reduction.eval_identity
#print axioms PlanarHgas.Hermite.reduce

-- HermiteResidue.lean
#print axioms PlanarHgas.Hermite.Reduction.residue

-- HermiteSolveCost.lean
#print axioms PlanarHgas.DenseRat.Binary.solveRun_eq
#print axioms PlanarHgas.DenseRat.Binary.solveRun_cost

-- HermiteTime.lean
#print axioms PlanarHgas.DenseRat.Binary.hermiteRun_eq
#print axioms PlanarHgas.DenseRat.Binary.rationalRun_bound

-- HermiteUnique.lean
#print axioms PlanarHgas.Hermite.Reduction.proportional

-- HermiteWord.lean
#print axioms PlanarHgas.DenseRat.Binary.hermiteRun_bound
#print axioms PlanarHgas.DenseRat.Binary.frameCost_mono
#print axioms PlanarHgas.DenseRat.Binary.runWord_eq
#print axioms PlanarHgas.DenseRat.Binary.runWord_bound

-- Homogenize.lean
#print axioms PlanarHgas.chartPoly_coeffs
#print axioms PlanarHgas.homogenize_eval
#print axioms PlanarHgas.homogenize_top
#print axioms PlanarHgas.even_natDegree_of_no_real_roots

-- IndexedRoots.lean
#print axioms PlanarHgas.IndexedRoots.unique
#print axioms PlanarHgas.IndexedRoots.gate_selects
#print axioms PlanarHgas.IndexedRoots.value_iff
#print axioms PlanarHgas.IndexedRoots.compile_spec
#print axioms PlanarHgas.IndexedRoots.gate_fp
#print axioms PlanarHgas.IndexedRoots.compile_fp

-- InputChecks.lean
#print axioms PlanarHgas.cast_intPoly
#print axioms PlanarHgas.deg_asRat
#print axioms PlanarHgas.zero_asRat
#print axioms PlanarHgas.validPair_spec
#print axioms PlanarHgas.value_ne
#print axioms PlanarHgas.validLabel_spec

-- IntegerField.lean
#print axioms PlanarHgas.IntegerForm.add
#print axioms PlanarHgas.IntegerForm.sub
#print axioms PlanarHgas.IntegerForm.mulX
#print axioms PlanarHgas.IntegerForm.mulY
#print axioms PlanarHgas.IntegerForm.from_poly
#print axioms PlanarHgas.IntegralInput.integer_forms
#print axioms PlanarHgas.integral_to_field
#print axioms PlanarHgas.algsum_to_bounded_field
#print axioms PlanarHgas.algsum_to_field

-- IntegralDegree.lean
#print axioms PlanarHgas.Newton.half_poles
#print axioms PlanarHgas.IntegralInput.simple_degree
#print axioms PlanarHgas.IntegralInput.degree_bound

-- IntegralField.lean
#print axioms PlanarHgas.spin_integral_sign

-- IntegralFieldReduction.lean
#print axioms PlanarHgas.IntegralField.numerator_eq
#print axioms PlanarHgas.IntegralField.build_components
#print axioms PlanarHgas.IntegralField.reduce_valid
#print axioms PlanarHgas.IntegralField.reduce_rotates
#print axioms PlanarHgas.IntegralField.reduce_spec
#print axioms PlanarHgas.IntegralField.reduce_degree
#print axioms PlanarHgas.IntegralField.reduce_bound
#print axioms PlanarHgas.IntegralField.reduce_bits

-- IntegralFieldSize.lean
#print axioms PlanarHgas.IntegralField.readPair_bounds
#print axioms PlanarHgas.IntegralField.reduce_size
#print axioms PlanarHgas.IntegralField.readPair_reduce_size
#print axioms PlanarHgas.BitWords.integralToGas_length

-- IntegralProgramSize.lean
#print axioms PlanarHgas.BitWords.readPair_listBits
#print axioms PlanarHgas.BitWords.zeroProgram_length
#print axioms PlanarHgas.BitWords.signProgram_length
#print axioms PlanarHgas.BitWords.integralToProgram_length

-- IntegralQuery.lean
#print axioms PlanarHgas.Newton.simple_poles_data
#print axioms PlanarHgas.Newton.simple_poles_integral

-- IntegralSlp.lean
#print axioms PlanarHgas.Newton.circuit_query
#print axioms PlanarHgas.Newton.fraction_output
#print axioms PlanarHgas.Newton.fraction_exists
#print axioms PlanarHgas.Newton.fraction_correct
#print axioms PlanarHgas.Newton.field_queries

-- IntegralSum.lean
#print axioms PlanarHgas.RealizedWithin.forget
#print axioms PlanarHgas.Realized.bounded
#print axioms PlanarHgas.realized_rat_within
#print axioms PlanarHgas.realized_rat
#print axioms PlanarHgas.RealizedWithin.rat_mul
#print axioms PlanarHgas.Realized.rat_mul
#print axioms PlanarHgas.RealizedWithin.add
#print axioms PlanarHgas.Realized.add
#print axioms PlanarHgas.realized_weighted_sum
#print axioms PlanarHgas.clear_positive
#print axioms PlanarHgas.RealizedWithin.integer
#print axioms PlanarHgas.Realized.integer

-- IntegralTerms.lean
#print axioms PlanarHgas.Subdivision.simpleTerms_spec
#print axioms PlanarHgas.DenseRat.integralTerms_valid
#print axioms PlanarHgas.DenseRat.integralTerms_spec

-- Intsign.lean
#print axioms PlanarHgas.intsign_field

-- IsolatingDisk.lean
#print axioms PlanarHgas.algebraic_polynomial
#print axioms PlanarHgas.isolating_disk_between
#print axioms PlanarHgas.isolating_disk

-- Labels.lean
#print axioms PlanarHgas.RootLabel.unique
#print axioms PlanarHgas.RootLabel.algebraic
#print axioms PlanarHgas.exists_label

-- LatticeBasic.lean
#print axioms PlanarHgas.Lattice.dot_comm
#print axioms PlanarHgas.Lattice.dot_add
#print axioms PlanarHgas.Lattice.dot_sub
#print axioms PlanarHgas.Lattice.dot_smul
#print axioms PlanarHgas.Lattice.sub_dot
#print axioms PlanarHgas.Lattice.smul_dot
#print axioms PlanarHgas.Lattice.sqLen_nonneg
#print axioms PlanarHgas.Lattice.sqLen_eq_zero
#print axioms PlanarHgas.Lattice.dot_proj
#print axioms PlanarHgas.Lattice.proj_sq
#print axioms PlanarHgas.Lattice.proj_le
#print axioms PlanarHgas.Lattice.gram_nonneg

-- LatticeCoeffHeight.lean
#print axioms PlanarHgas.Lattice.pivot_lower
#print axioms PlanarHgas.Lattice.combine_abs
#print axioms PlanarHgas.Lattice.residual_snoc
#print axioms PlanarHgas.Lattice.coeffs_snoc
#print axioms PlanarHgas.Lattice.coeffs_abs_prefix
#print axioms PlanarHgas.Lattice.coeffs_bits

-- LatticeGram.lean
#print axioms PlanarHgas.Lattice.gramMatrix_det_succ
#print axioms PlanarHgas.Lattice.gram_ofFn
#print axioms PlanarHgas.Lattice.gram_eq_det
#print axioms PlanarHgas.Lattice.gram_integral
#print axioms PlanarHgas.Lattice.gram_ge_one
#print axioms PlanarHgas.Lattice.gram_bound

-- LatticeHeight.lean
#print axioms PlanarHgas.Lattice.residual_add
#print axioms PlanarHgas.Lattice.residual_sq_le
#print axioms PlanarHgas.Lattice.residual_dot
#print axioms PlanarHgas.Lattice.gram_snoc
#print axioms PlanarHgas.Lattice.scaled_dot_int
#print axioms PlanarHgas.Lattice.residual_common_den
#print axioms PlanarHgas.Lattice.coord_abs
#print axioms PlanarHgas.Lattice.int_bits_of_abs
#print axioms PlanarHgas.Lattice.residual_bits
#print axioms PlanarHgas.Lattice.prefix_residual_bits

-- LatticeLoop.lean
#print axioms PlanarHgas.Lattice.step_none
#print axioms PlanarHgas.Lattice.step_decomp
#print axioms PlanarHgas.Lattice.step_spec
#print axioms PlanarHgas.Lattice.run_spec
#print axioms PlanarHgas.Lattice.budget_spec
#print axioms PlanarHgas.Lattice.short_spec

-- LatticeLoopBound.lean
#print axioms PlanarHgas.Lattice.run_preserves
#print axioms PlanarHgas.Lattice.run_length
#print axioms PlanarHgas.Lattice.run_integral
#print axioms PlanarHgas.Lattice.step_norm_bound
#print axioms PlanarHgas.Lattice.run_norm_bound
#print axioms PlanarHgas.Lattice.run_bound
#print axioms PlanarHgas.Lattice.run_budget_bound
#print axioms PlanarHgas.Lattice.short_bound
#print axioms PlanarHgas.Lattice.short_integral
#print axioms PlanarHgas.Lattice.run_coordinates

-- LatticePotential.lean
#print axioms PlanarHgas.Lattice.prefix_pos
#print axioms PlanarHgas.Lattice.potential_lower
#print axioms PlanarHgas.Lattice.potential_upper
#print axioms PlanarHgas.Lattice.potential_decrease

-- LatticeProj.lean
#print axioms PlanarHgas.Lattice.proj_zero
#print axioms PlanarHgas.Lattice.proj_self
#print axioms PlanarHgas.Lattice.proj_sub
#print axioms PlanarHgas.Lattice.proj_add
#print axioms PlanarHgas.Lattice.proj_smul
#print axioms PlanarHgas.Lattice.proj_int
#print axioms PlanarHgas.Lattice.residual_nil
#print axioms PlanarHgas.Lattice.residual_cons

-- LatticeReduced.lean
#print axioms PlanarHgas.Lattice.gram_ofFn_pos_iff
#print axioms PlanarHgas.Lattice.gram_pos_iff_independent
#print axioms PlanarHgas.Lattice.gram_pos_of_independent
#print axioms PlanarHgas.Lattice.lattice_on_line
#print axioms PlanarHgas.Lattice.proj_mem_lattice
#print axioms PlanarHgas.Lattice.Reduced.proj_tail
#print axioms PlanarHgas.Lattice.Reduced.first
#print axioms PlanarHgas.Lattice.reduced_short_tail
#print axioms PlanarHgas.Lattice.reduced_short

-- LatticeRunHeight.lean
#print axioms PlanarHgas.Lattice.run_prefix_sizes
#print axioms PlanarHgas.Lattice.run_round_bits
#print axioms PlanarHgas.Lattice.run_drop_bits

-- LatticeSeek.lean
#print axioms PlanarHgas.Lattice.seek_spec
#print axioms PlanarHgas.Lattice.seek_bad
#print axioms PlanarHgas.Lattice.seek_none

-- LatticeShorten.lean
#print axioms PlanarHgas.Lattice.combine_mem
#print axioms PlanarHgas.Lattice.proj_combine
#print axioms PlanarHgas.Lattice.shorten_mem
#print axioms PlanarHgas.Lattice.shorten_nil
#print axioms PlanarHgas.Lattice.shorten_cons
#print axioms PlanarHgas.Lattice.proj_shorten
#print axioms PlanarHgas.Lattice.mu_shorten
#print axioms PlanarHgas.Lattice.shorten_step
#print axioms PlanarHgas.Lattice.shorten_single
#print axioms PlanarHgas.Lattice.shorten_bound
#print axioms PlanarHgas.Lattice.shorten_input_bound

-- LatticeShortenHeight.lean
#print axioms PlanarHgas.Lattice.VecSized.mono
#print axioms PlanarHgas.Lattice.VecSized.sub
#print axioms PlanarHgas.Lattice.VecSized.smul
#print axioms PlanarHgas.Lattice.VecSized.partial_sum
#print axioms PlanarHgas.Lattice.VecSized.dot_bits
#print axioms PlanarHgas.Lattice.VecSized.sqLen_bits
#print axioms PlanarHgas.Lattice.VecSized.mu_bits
#print axioms PlanarHgas.Lattice.VecSized.proj_bits
#print axioms PlanarHgas.Lattice.int_cast_sized
#print axioms PlanarHgas.Lattice.combine_bits
#print axioms PlanarHgas.Lattice.residual_vecSized
#print axioms PlanarHgas.Lattice.prefix_vectors
#print axioms PlanarHgas.Lattice.prefix_coefficients
#print axioms PlanarHgas.Lattice.prefix_shorten_bits
#print axioms PlanarHgas.Lattice.shorten_bits
#print axioms PlanarHgas.Lattice.coeffs_step_bits

-- LatticeSpan.lean
#print axioms PlanarHgas.Lattice.lattice_mem
#print axioms PlanarHgas.Lattice.lattice_le
#print axioms PlanarHgas.Lattice.lattice_mono
#print axioms PlanarHgas.Lattice.lattice_replace
#print axioms PlanarHgas.Lattice.integral_span
#print axioms PlanarHgas.Lattice.integral_of_lattice_eq

-- LatticeStep.lean
#print axioms PlanarHgas.Lattice.residual_shorten
#print axioms PlanarHgas.Lattice.gram_shorten
#print axioms PlanarHgas.Lattice.gram_replace
#print axioms PlanarHgas.Lattice.gram_decrease

-- LatticeStored.lean
#print axioms PlanarHgas.Lattice.Stored.lookup
#print axioms PlanarHgas.Lattice.Stored.project_get
#print axioms PlanarHgas.Lattice.Stored.projectRows_eq
#print axioms PlanarHgas.Lattice.Stored.remainder_get
#print axioms PlanarHgas.Lattice.Stored.coefficients_eq
#print axioms PlanarHgas.Lattice.Stored.test_eq
#print axioms PlanarHgas.Lattice.Stored.findDrop_eq
#print axioms PlanarHgas.Lattice.Stored.exchange_get
#print axioms PlanarHgas.Lattice.Stored.advance_eq
#print axioms PlanarHgas.Lattice.Stored.loop_eq
#print axioms PlanarHgas.Lattice.Stored.first_get

-- LatticeSwap.lean
#print axioms PlanarHgas.Lattice.gram_cons
#print axioms PlanarHgas.Lattice.proj_of_dot
#print axioms PlanarHgas.Lattice.residual_append
#print axioms PlanarHgas.Lattice.gram_append
#print axioms PlanarHgas.Lattice.proj_exchange
#print axioms PlanarHgas.Lattice.sqLen_exchange
#print axioms PlanarHgas.Lattice.gram_exchange

-- LocalAttraction.lean
#print axioms PlanarHgas.Lyapunov.complete_of_scales
#print axioms PlanarHgas.gas_iff_stable_local
#print axioms PlanarHgas.dense_scales
#print axioms PlanarHgas.dense_rotating_centre_iff

-- LocalBound.lean
#print axioms PlanarHgas.periodic_bound
#print axioms PlanarHgas.first_exit

-- LogDistance.lean
#print axioms PlanarHgas.log_distance

-- Lyapunov.lean
#print axioms PlanarHgas.circleBound_iff
#print axioms PlanarHgas.dense_analytic
#print axioms PlanarHgas.dense_ray_lyapunov_iff
#print axioms PlanarHgas.dense_lyapunov_iff

-- MahlerSeparation.lean
#print axioms PlanarHgas.FactorHeight.discr_norm_eq
#print axioms PlanarHgas.FactorHeight.discr_ge_one
#print axioms PlanarHgas.FactorHeight.mahler_pair
#print axioms PlanarHgas.FactorHeight.mahler_separation_discr
#print axioms PlanarHgas.FactorHeight.mahler_separation
#print axioms PlanarHgas.FactorHeight.cauchy_integer
#print axioms PlanarHgas.FactorHeight.landau_integer
#print axioms PlanarHgas.FactorHeight.polyfacts

-- MahlerVandermonde.lean
#print axioms PlanarHgas.FactorHeight.hadamard_sq
#print axioms PlanarHgas.FactorHeight.vandermonde_gap

-- MainResults.lean
#print axioms PlanarHgas.Main.variable_degree
#print axioms PlanarHgas.Main.centres
#print axioms PlanarHgas.Main.fixed_odd
#print axioms PlanarHgas.Main.fixed_even
#print axioms PlanarHgas.Main.fixed_time
#print axioms PlanarHgas.Main.weighted
#print axioms PlanarHgas.Main.weighted_complete

-- MajorityBlocks.lean
#print axioms PlanarHgas.FixedField.pad_pos
#print axioms PlanarHgas.FixedField.pad_le
#print axioms PlanarHgas.FixedField.pad_ge
#print axioms PlanarHgas.FixedField.slotLabel_eq
#print axioms PlanarHgas.FixedField.project_length
#print axioms PlanarHgas.FixedField.project_length_le
#print axioms PlanarHgas.FixedField.project_bit
#print axioms PlanarHgas.FixedField.project_digit
#print axioms PlanarHgas.FixedField.read_project

-- MajorityDistance.lean
#print axioms PlanarHgas.Circuits.Lower.layer_card
#print axioms PlanarHgas.Circuits.Lower.interpolate_low
#print axioms PlanarHgas.Circuits.Lower.interpolate_val
#print axioms PlanarHgas.Circuits.Lower.add_zero_iff
#print axioms PlanarHgas.Circuits.Lower.annihilator
#print axioms PlanarHgas.Circuits.Lower.distance

-- MajorityLayer.lean
#print axioms PlanarHgas.Circuits.Lower.layer_bound
#print axioms PlanarHgas.Circuits.Lower.exp_dominates

-- MajorityLower.lean
#print axioms PlanarHgas.Circuits.Lower.word_count
#print axioms PlanarHgas.Circuits.Lower.agrees
#print axioms PlanarHgas.Circuits.Lower.majority_lower

-- MajorityPosition.lean
#print axioms PlanarHgas.FixedField.Position.highest_iff
#print axioms PlanarHgas.FixedField.Position.padding_iff
#print axioms PlanarHgas.FixedField.Position.middle_iff
#print axioms PlanarHgas.FixedField.Position.lengthRule_iff
#print axioms PlanarHgas.FixedField.Position.oneMag_iff
#print axioms PlanarHgas.FixedField.Position.sourceMag_iff
#print axioms PlanarHgas.FixedField.Position.wire_address
#print axioms PlanarHgas.FixedField.Position.mark_iff
#print axioms PlanarHgas.FixedField.Position.one_iff
#print axioms PlanarHgas.FixedField.Position.source_iff
#print axioms PlanarHgas.FixedField.Position.zero_iff
#print axioms PlanarHgas.FixedField.Position.output_length
#print axioms PlanarHgas.FixedField.Position.output_bit

-- MajorityProjection.lean
#print axioms PlanarHgas.FixedField.projected_dense
#print axioms PlanarHgas.FixedField.empty_dense
#print axioms PlanarHgas.FixedField.project_spec

-- MajorityWires.lean
#print axioms PlanarHgas.FixedField.vote_bound
#print axioms PlanarHgas.FixedField.vote_sum
#print axioms PlanarHgas.FixedField.pick_source
#print axioms PlanarHgas.FixedField.pick_eval
#print axioms PlanarHgas.FixedField.anyIndex_spec
#print axioms PlanarHgas.FixedField.aAt_unique
#print axioms PlanarHgas.FixedField.highAt_unique
#print axioms PlanarHgas.FixedField.wireA_spec
#print axioms PlanarHgas.FixedField.wireE_spec
#print axioms PlanarHgas.FixedField.wireB_spec

-- MinpolyBounds.lean
#print axioms PlanarHgas.TraceTest.primitive_minpoly
#print axioms PlanarHgas.TraceTest.evalBits_mono
#print axioms PlanarHgas.TraceTest.eval_upper_bound
#print axioms PlanarHgas.TraceTest.eval_lower_bound

-- MinpolyLists.lean
#print axioms PlanarHgas.TraceTest.ofFn_coeff
#print axioms PlanarHgas.TraceTest.ofFn_degree
#print axioms PlanarHgas.TraceTest.ofFn_ne
#print axioms PlanarHgas.TraceTest.ofFn_bound
#print axioms PlanarHgas.TraceTest.ofFn_intPoly
#print axioms PlanarHgas.TraceTest.listMean_eq
#print axioms PlanarHgas.TraceTest.listMean_spec

-- MinpolySearch.lean
#print axioms PlanarHgas.TraceTest.seekFrom_spec
#print axioms PlanarHgas.TraceTest.recover_spec
#print axioms PlanarHgas.TraceTest.evaluations
#print axioms PlanarHgas.TraceTest.isZero_spec

-- MobiusGeometry.lean
#print axioms PlanarHgas.circlePole_im
#print axioms PlanarHgas.circle_den_ne
#print axioms PlanarHgas.circle_factor
#print axioms PlanarHgas.real_sub_pole_ne
#print axioms PlanarHgas.circlePoint_ne
#print axioms PlanarHgas.circle_summand

-- MobiusIntegral.lean
#print axioms PlanarHgas.disk_integral
#print axioms PlanarHgas.root_integral

-- MobiusPolynomial.lean
#print axioms PlanarHgas.mobius_polynomials

-- Necessity.lean
#print axioms PlanarHgas.not_gas_of_equilibrium
#print axioms PlanarHgas.gas_radial_neg
#print axioms PlanarHgas.gas_turn_neg

-- Newton.lean
#print axioms PlanarHgas.Newton.initial_denominator_ne_zero
#print axioms PlanarHgas.Newton.ratio_lt_one
#print axioms PlanarHgas.Newton.power_lt_one
#print axioms PlanarHgas.Newton.denominator_ne_zero
#print axioms PlanarHgas.Newton.closed_form
#print axioms PlanarHgas.Newton.iterate_ne_zero
#print axioms PlanarHgas.Newton.error_identity
#print axioms PlanarHgas.Newton.error_le
#print axioms PlanarHgas.Newton.evaluations_isUnit

-- NewtonQuery.lean
#print axioms PlanarHgas.Newton.newton_query
#print axioms PlanarHgas.Newton.intsign_newton

-- NewtonSize.lean
#print axioms PlanarHgas.Newton.sigma0_bound
#print axioms PlanarHgas.Newton.sumBits_bound
#print axioms PlanarHgas.Newton.separationBits_bound
#print axioms PlanarHgas.Newton.precision_argument_bound
#print axioms PlanarHgas.Newton.steps_bound
#print axioms PlanarHgas.Newton.query_gates_bound
#print axioms PlanarHgas.Newton.coefficient_width
#print axioms PlanarHgas.Newton.precision_argument_width
#print axioms PlanarHgas.Newton.coefficient_gates
#print axioms PlanarHgas.Newton.inputGates_bound
#print axioms PlanarHgas.Newton.loadCoefficients_values
#print axioms PlanarHgas.Newton.dense_input_bound

-- Oracle.lean
#print axioms PlanarHgas.BitModel.OracleProgram.output_fp
#print axioms PlanarHgas.BitModel.TuringReduces.inP
#print axioms PlanarHgas.BitModel.Reduces.turing
#print axioms PlanarHgas.BitModel.closedNP
#print axioms PlanarHgas.BitModel.barrier_upper
#print axioms PlanarHgas.BitModel.ssr_of_hgas_NP
#print axioms PlanarHgas.BitModel.ssr_of_hgas_P
#print axioms PlanarHgas.BitModel.conditional_hls_inP
#print axioms PlanarHgas.BitModel.barrier_lower
#print axioms PlanarHgas.BitModel.arbitrarily_close
#print axioms PlanarHgas.BitModel.posSLP_barrier

-- OracleBuild.lean
#print axioms PlanarHgas.Stack.Ask.Compiled.plain
#print axioms PlanarHgas.Stack.Ask.Compiled.reindex
#print axioms PlanarHgas.Stack.Ask.Compiled.param
#print axioms PlanarHgas.Stack.Ask.Compiled.trans
#print axioms PlanarHgas.Stack.Ask.Compiled.congr
#print axioms PlanarHgas.Stack.Ask.Compiled.query
#print axioms PlanarHgas.Stack.Ask.Compiled.pair
#print axioms PlanarHgas.Stack.Ask.Compiled.append
#print axioms PlanarHgas.Stack.Ask.Compiled.loop
#print axioms PlanarHgas.Stack.Ask.Compiled.polytime

-- OracleClassification.lean
#print axioms PlanarHgas.BitModel.OracleLevel.machine
#print axioms PlanarHgas.BitModel.TimeWith.machine
#print axioms PlanarHgas.BitModel.TimeAt.machine
#print axioms PlanarHgas.BitModel.CountingHierarchy.machine
#print axioms PlanarHgas.Stack.Ask.posSLP_three
#print axioms PlanarHgas.Stack.Ask.hgas_three
#print axioms PlanarHgas.Stack.Ask.intsign_three

-- OracleCompile.lean
#print axioms PlanarHgas.BitModel.Relative.output
#print axioms PlanarHgas.BitModel.Typed.plain
#print axioms PlanarHgas.BitModel.Typed.pair
#print axioms PlanarHgas.BitModel.Typed.pre
#print axioms PlanarHgas.BitModel.Typed.post
#print axioms PlanarHgas.BitModel.Typed.query
#print axioms PlanarHgas.BitModel.Typed.iterate
#print axioms PlanarHgas.BitModel.Relative.compile
#print axioms PlanarHgas.BitModel.Relative.raw
#print axioms PlanarHgas.BitModel.Relative.machine
#print axioms PlanarHgas.BitModel.Relative.polytime

-- OracleEquivalence.lean
#print axioms PlanarHgas.Stack.Ask.Polytime.relative
#print axioms PlanarHgas.Stack.Ask.polytime_iff
#print axioms PlanarHgas.Stack.Ask.decision_iff
#print axioms PlanarHgas.Stack.Ask.Level.typed
#print axioms PlanarHgas.Stack.Ask.level_iff
#print axioms PlanarHgas.Stack.Ask.timeWith_iff
#print axioms PlanarHgas.Stack.Ask.timeAt_iff
#print axioms PlanarHgas.Stack.Ask.hierarchy_iff
#print axioms PlanarHgas.Stack.Ask.TimeWith.turing
#print axioms PlanarHgas.Stack.Ask.turing_iff
#print axioms PlanarHgas.Stack.Ask.Hierarchy.pspace
#print axioms PlanarHgas.Stack.Ask.counting_chain
#print axioms PlanarHgas.BitModel.TimeWith.turing
#print axioms PlanarHgas.BitModel.timeWith_iff_turing

-- OracleExec.lean
#print axioms PlanarHgas.Stack.Ask.Routine.Runs.plain
#print axioms PlanarHgas.Stack.Ask.Routine.Runs.mono
#print axioms PlanarHgas.Stack.Ask.Routine.Runs.seq
#print axioms PlanarHgas.Stack.Ask.Routine.Runs.under
#print axioms PlanarHgas.Stack.Ask.Routine.Runs.query
#print axioms PlanarHgas.Stack.Ask.Routine.Runs.stop
#print axioms PlanarHgas.Stack.Ask.Routine.Runs.again
#print axioms PlanarHgas.Stack.Ask.Routine.Runs.machine

-- OracleReverse.lean
#print axioms PlanarHgas.Stack.Ask.state_width
#print axioms PlanarHgas.Stack.Ask.Machine.program

-- OracleStack.lean
#print axioms PlanarHgas.Stack.Ask.Machine.bound
#print axioms PlanarHgas.Stack.Ask.Path.trans
#print axioms PlanarHgas.Stack.Ask.Path.first
#print axioms PlanarHgas.Stack.Ask.Path.final
#print axioms PlanarHgas.Stack.Ask.Path.act
#print axioms PlanarHgas.Stack.Ask.Path.single
#print axioms PlanarHgas.Stack.Ask.Path.enter
#print axioms PlanarHgas.Stack.Ask.Path.exit
#print axioms PlanarHgas.Stack.Ask.pure_path

-- PPEmbed.lean
#print axioms PlanarHgas.BitModel.PP.encode_fp
#print axioms PlanarHgas.BitModel.PP.decode_fp
#print axioms PlanarHgas.BitModel.PP.decode_encode
#print axioms PlanarHgas.BitModel.PP.embed
#print axioms PlanarHgas.BitModel.PP.counts_of_CH

-- PPLevel.lean
#print axioms PlanarHgas.BitModel.PP.Round.deterministic_iff
#print axioms PlanarHgas.BitModel.PP.join_true
#print axioms PlanarHgas.BitModel.PP.join_false
#print axioms PlanarHgas.BitModel.PP.Level.join
#print axioms PlanarHgas.BitModel.PP.Level.mono
#print axioms PlanarHgas.BitModel.PP.Level.compl
#print axioms PlanarHgas.BitModel.PP.Level.inter

-- PPMachine.lean
#print axioms PlanarHgas.BitModel.PP.parse_fp
#print axioms PlanarHgas.BitModel.PP.Level.machine
#print axioms PlanarHgas.BitModel.PP.hierarchy_of_CH
#print axioms PlanarHgas.BitModel.PP.posSLP_hierarchy
#print axioms PlanarHgas.BitModel.PP.algsum_hierarchy
#print axioms PlanarHgas.BitModel.PP.intsign_hierarchy
#print axioms PlanarHgas.BitModel.PP.ssr_hierarchy
#print axioms PlanarHgas.BitModel.PP.hgas_hierarchy
#print axioms PlanarHgas.BitModel.PP.hls_hierarchy
#print axioms PlanarHgas.BitModel.PP.centre_hierarchy
#print axioms PlanarHgas.BitModel.PP.qhgas_hierarchy
#print axioms PlanarHgas.BitModel.PP.type_hierarchy

-- PartialFractions.lean
#print axioms PlanarHgas.proper_fractions_map
#print axioms PlanarHgas.proper_fractions

-- PeriodicOrbit.lean
#print axioms PlanarHgas.periodicOrbit_of_return
#print axioms PlanarHgas.PeriodicOrbit.returns
#print axioms PlanarHgas.PeriodicOrbit.not_gas

-- Polar.lean
#print axioms PlanarHgas.radius_sq
#print axioms PlanarHgas.continuous_radius
#print axioms PlanarHgas.continuous_radial
#print axioms PlanarHgas.continuous_angular
#print axioms PlanarHgas.contDiff_angular
#print axioms PlanarHgas.periodic_radial
#print axioms PlanarHgas.periodic_angular
#print axioms PlanarHgas.polar_lift_from
#print axioms PlanarHgas.polar_lift

-- PoleBoxes.lean
#print axioms PlanarHgas.Subdivision.outer_pos
#print axioms PlanarHgas.Subdivision.outer_bound
#print axioms PlanarHgas.Subdivision.keep_complete
#print axioms PlanarHgas.Subdivision.keep_sound
#print axioms PlanarHgas.Subdivision.boxes_bound
#print axioms PlanarHgas.Subdivision.depth_spec
#print axioms PlanarHgas.Subdivision.samples_spec

-- PoleIntegral.lean
#print axioms PlanarHgas.pole_limit

-- PolePrecision.lean
#print axioms PlanarHgas.PolePrecision.dyadic_threshold
#print axioms PlanarHgas.PolePrecision.estimate

-- PolePrecisionBounds.lean
#print axioms PlanarHgas.PolePrecision.represents_of_separable
#print axioms PlanarHgas.PolePrecision.label_of_root

-- PolePrecisionInput.lean
#print axioms PlanarHgas.PolePrecision.disk_bound
#print axioms PlanarHgas.PolePrecision.pole_bounds
#print axioms PlanarHgas.PolePrecision.poleBits_bound
#print axioms PlanarHgas.PolePrecision.label_of_approx

-- PolePrecisionLabel.lean
#print axioms PlanarHgas.PolePrecision.exists_approx
#print axioms PlanarHgas.PolePrecision.beta_rat
#print axioms PlanarHgas.PolePrecision.interval_represents

-- PoleSums.lean
#print axioms PlanarHgas.pole_symmetric
#print axioms PlanarHgas.integral_of_fractions

-- PositiveIsolation.lean
#print axioms PlanarHgas.PositiveIsolation.count_eq
#print axioms PlanarHgas.PositiveIsolation.rank
#print axioms PlanarHgas.PositiveIsolation.before
#print axioms PlanarHgas.PositiveIsolation.root_le
#print axioms PlanarHgas.PositiveIsolation.cell_size
#print axioms PlanarHgas.PositiveIsolation.cell_spec
#print axioms PlanarHgas.PositiveIsolation.interval_spec

-- Preprocessing.lean
#print axioms PlanarHgas.ray_chart
#print axioms PlanarHgas.dense_gas_iff_arithmetic

-- ProductApprox.lean
#print axioms PlanarHgas.DenseRat.approx_spec
#print axioms PlanarHgas.DenseRat.coarse_bound
#print axioms PlanarHgas.DenseRat.pairMid_error

-- ProductHeight.lean
#print axioms PlanarHgas.DenseRat.productBits_mono
#print axioms PlanarHgas.DenseRat.productMonic_slots
#print axioms PlanarHgas.DenseRat.productList_bits
#print axioms PlanarHgas.DenseRat.productList_sepBits
#print axioms PlanarHgas.DenseRat.productList_listBits

-- ProductLabel.lean
#print axioms PlanarHgas.DenseRat.labelled_nonzero
#print axioms PlanarHgas.DenseRat.productLabel_spec

-- ProductLabelSize.lean
#print axioms PlanarHgas.DenseRat.productLabelCost_mono
#print axioms PlanarHgas.DenseRat.pairBitsNeeded_le
#print axioms PlanarHgas.DenseRat.productLabel_size
#print axioms PlanarHgas.DenseRat.productLabel_bound
#print axioms PlanarHgas.DenseRat.productLabel_input
#print axioms PlanarHgas.BitWords.traceSummand_bound
#print axioms PlanarHgas.BitWords.readAlg_productLabel_input

-- QEComplex.lean
#print axioms PlanarHgas.QE.CRegular.congr
#print axioms PlanarHgas.QE.CRegular.ofReal
#print axioms PlanarHgas.QE.CRegular.zero
#print axioms PlanarHgas.QE.CRegular.one
#print axioms PlanarHgas.QE.CRegular.add
#print axioms PlanarHgas.QE.CRegular.neg
#print axioms PlanarHgas.QE.CRegular.sub
#print axioms PlanarHgas.QE.CRegular.conjugate
#print axioms PlanarHgas.QE.CRegular.mul
#print axioms PlanarHgas.QE.CRegular.pow
#print axioms PlanarHgas.QE.CRegular.sum
#print axioms PlanarHgas.QE.CRegular.prod
#print axioms PlanarHgas.QE.CRegular.eqZero
#print axioms PlanarHgas.QE.CRegular.eq
#print axioms PlanarHgas.QE.Family.ofReal
#print axioms PlanarHgas.QE.CFamily.congr
#print axioms PlanarHgas.QE.CFamily.constant
#print axioms PlanarHgas.QE.CFamily.zero
#print axioms PlanarHgas.QE.CFamily.one
#print axioms PlanarHgas.QE.CFamily.Xpow
#print axioms PlanarHgas.QE.CFamily.add
#print axioms PlanarHgas.QE.CFamily.neg
#print axioms PlanarHgas.QE.CFamily.sub
#print axioms PlanarHgas.QE.CFamily.mul
#print axioms PlanarHgas.QE.CFamily.conjugate
#print axioms PlanarHgas.QE.CFamily.sum
#print axioms PlanarHgas.QE.CFamily.prod
#print axioms PlanarHgas.QE.CFamily.eval
#print axioms PlanarHgas.QE.CFamily.degree
#print axioms PlanarHgas.QE.CFamily.lead
#print axioms PlanarHgas.QE.CFamily.isZero
#print axioms PlanarHgas.QE.CFamily.eq
#print axioms PlanarHgas.QE.CFamily.monic

-- QEComposition.lean
#print axioms PlanarHgas.QE.Piece.comp
#print axioms PlanarHgas.QE.Disc.comp
#print axioms PlanarHgas.QE.Regular.comp
#print axioms PlanarHgas.QE.Regular.pullback
#print axioms PlanarHgas.QE.Regular.fst
#print axioms PlanarHgas.QE.closure_regular
#print axioms PlanarHgas.QE.extendBy_regular
#print axioms PlanarHgas.QE.extend_regular
#print axioms PlanarHgas.QE.Disc.substitute
#print axioms PlanarHgas.QE.Regular.substitute
#print axioms PlanarHgas.QE.Disc.substitute_coords
#print axioms PlanarHgas.QE.Regular.substitute_coords

-- QEDegree.lean
#print axioms PlanarHgas.QE.Disc.index
#print axioms PlanarHgas.QE.Disc.bounded
#print axioms PlanarHgas.QE.Family.ite
#print axioms PlanarHgas.QE.Family.degree
#print axioms PlanarHgas.QE.Family.lead
#print axioms PlanarHgas.QE.Family.isZero
#print axioms PlanarHgas.QE.Family.top
#print axioms PlanarHgas.QE.Family.bot

-- QEExtend.lean
#print axioms PlanarHgas.QE.extend_fst
#print axioms PlanarHgas.QE.extend_snd
#print axioms PlanarHgas.QE.Piece.pullback
#print axioms PlanarHgas.QE.Disc.pullback
#print axioms PlanarHgas.QE.Disc.weaken
#print axioms PlanarHgas.QE.Disc.fst
#print axioms PlanarHgas.QE.extendBy_fst
#print axioms PlanarHgas.QE.extendBy_coord
#print axioms PlanarHgas.QE.extendBy_pullback
#print axioms PlanarHgas.QE.extendVec_fst
#print axioms PlanarHgas.QE.extendVec_coord
#print axioms PlanarHgas.QE.Projects.exists_fin
#print axioms PlanarHgas.QE.Projects.exists_coords
#print axioms PlanarHgas.QE.Projects.exists_vec
#print axioms PlanarHgas.QE.extendComplex_fst
#print axioms PlanarHgas.QE.extendComplex_re
#print axioms PlanarHgas.QE.extendComplex_im
#print axioms PlanarHgas.QE.Projects.exists_complex
#print axioms PlanarHgas.QE.extendComplexVec_fst
#print axioms PlanarHgas.QE.extendComplexVec_re
#print axioms PlanarHgas.QE.extendComplexVec_im
#print axioms PlanarHgas.QE.Projects.exists_complex_vec
#print axioms PlanarHgas.QE.Projects.forall_real
#print axioms PlanarHgas.QE.Projects.forall_vec
#print axioms PlanarHgas.QE.Projects.forall_complex
#print axioms PlanarHgas.QE.Projects.forall_complex_vec

-- QEFactor.lean
#print axioms PlanarHgas.QE.CFamily.pullback
#print axioms PlanarHgas.QE.Projects.upper_roots
#print axioms PlanarHgas.QE.chart_family
#print axioms PlanarHgas.QE.chart_families
#print axioms PlanarHgas.QE.Projects.factor_witness
#print axioms PlanarHgas.QE.disc_factorWitness
#print axioms PlanarHgas.QE.regular_factorSign

-- QEFamily.lean
#print axioms PlanarHgas.QE.Regular.sum
#print axioms PlanarHgas.QE.Disc.finset_all
#print axioms PlanarHgas.QE.Disc.all
#print axioms PlanarHgas.QE.Family.congr
#print axioms PlanarHgas.QE.Family.constant
#print axioms PlanarHgas.QE.Family.zero
#print axioms PlanarHgas.QE.Family.one
#print axioms PlanarHgas.QE.Family.Xpow
#print axioms PlanarHgas.QE.Family.add
#print axioms PlanarHgas.QE.Family.neg
#print axioms PlanarHgas.QE.Family.sub
#print axioms PlanarHgas.QE.Family.mul
#print axioms PlanarHgas.QE.Family.deriv

-- QEFixed.lean
#print axioms PlanarHgas.QE.disc_witness
#print axioms PlanarHgas.QE.disc_decision

-- QEPiece.lean
#print axioms PlanarHgas.QE.Piece.extend
#print axioms PlanarHgas.QE.Piece.congr
#print axioms PlanarHgas.QE.Disc.const
#print axioms PlanarHgas.QE.Disc.bindPiece
#print axioms PlanarHgas.QE.Disc.bind
#print axioms PlanarHgas.QE.Disc.map
#print axioms PlanarHgas.QE.Disc.zip
#print axioms PlanarHgas.QE.Disc.congr
#print axioms PlanarHgas.QE.Disc.ite
#print axioms PlanarHgas.QE.Disc.sign
#print axioms PlanarHgas.QE.negative_iff
#print axioms PlanarHgas.QE.positive_iff
#print axioms PlanarHgas.QE.Disc.tests

-- QEProjection.lean
#print axioms PlanarHgas.QE.Family.variableX
#print axioms PlanarHgas.QE.polynomial_on_line
#print axioms PlanarHgas.QE.projects
#print axioms PlanarHgas.QE.Disc.exists_real

-- QEQuasi.lean
#print axioms PlanarHgas.QE.disc_weighted

-- QERay.lean
#print axioms PlanarHgas.QE.regular_dense
#print axioms PlanarHgas.QE.disc_has_ray
#print axioms PlanarHgas.QE.disc_no_ray
#print axioms PlanarHgas.QE.disc_ray_negative
#print axioms PlanarHgas.QE.disc_ray_nonpositive
#print axioms PlanarHgas.QE.disc_circleBound
#print axioms PlanarHgas.QE.disc_ray_gas_test
#print axioms PlanarHgas.QE.disc_ray_lyapunov_test
#print axioms PlanarHgas.QE.disc_ray_gas
#print axioms PlanarHgas.QE.disc_ray_lyapunov
#print axioms PlanarHgas.QE.disc_ray_centre

-- QEScalar.lean
#print axioms PlanarHgas.QE.Regular.frac
#print axioms PlanarHgas.QE.Regular.of_mem
#print axioms PlanarHgas.QE.Regular.zero
#print axioms PlanarHgas.QE.Regular.one
#print axioms PlanarHgas.QE.Regular.natCast
#print axioms PlanarHgas.QE.Regular.congr
#print axioms PlanarHgas.QE.Regular.inv
#print axioms PlanarHgas.QE.Regular.neg
#print axioms PlanarHgas.QE.Regular.mul
#print axioms PlanarHgas.QE.Regular.div
#print axioms PlanarHgas.QE.zero_iff
#print axioms PlanarHgas.QE.Regular.sign
#print axioms PlanarHgas.QE.Regular.eqZero
#print axioms PlanarHgas.QE.Regular.ite
#print axioms PlanarHgas.QE.Regular.add
#print axioms PlanarHgas.QE.Regular.sub

-- QESigns.lean
#print axioms PlanarHgas.QE.Disc.factor
#print axioms PlanarHgas.QE.Disc.tuple
#print axioms PlanarHgas.QE.Family.listProd
#print axioms PlanarHgas.QE.Family.prod
#print axioms PlanarHgas.QE.Family.rootPatterns
#print axioms PlanarHgas.QE.Family.patterns

-- QESturm.lean
#print axioms PlanarHgas.QE.Family.mod
#print axioms PlanarHgas.QE.Family.endpoint
#print axioms PlanarHgas.QE.Family.queryLoop
#print axioms PlanarHgas.QE.Family.query

-- QEWitness.lean
#print axioms PlanarHgas.QE.readPoly_coeff
#print axioms PlanarHgas.QE.readPoly_family
#print axioms PlanarHgas.QE.rotating_witness

-- Quasi.lean
#print axioms PlanarHgas.Quasi.positions_count

-- QuasiAngle.lean
#print axioms PlanarHgas.Quasi.Turn.speed_continuous
#print axioms PlanarHgas.Quasi.Turn.dangle
#print axioms PlanarHgas.Quasi.Turn.angle_continuous
#print axioms PlanarHgas.Quasi.Turn.coordinates
#print axioms PlanarHgas.Quasi.Turn.onS
#print axioms PlanarHgas.Quasi.Turn.angle_odd
#print axioms PlanarHgas.Quasi.Turn.angle_even

-- QuasiAxis.lean
#print axioms PlanarHgas.Quasi.vertical_axis
#print axioms PlanarHgas.Quasi.horizontal_axis
#print axioms PlanarHgas.Quasi.Weight.has_factor
#print axioms PlanarHgas.Quasi.angular_radial_factors
#print axioms PlanarHgas.Quasi.Factor.off_axis
#print axioms PlanarHgas.Quasi.Factor.negative_on_circle
#print axioms PlanarHgas.Quasi.zero_angular
#print axioms PlanarHgas.Quasi.zero_radial
#print axioms PlanarHgas.Quasi.slope_preimage
#print axioms PlanarHgas.Quasi.slope_of_off_axis
#print axioms PlanarHgas.Quasi.sign_preimage
#print axioms PlanarHgas.Quasi.rotating_iff_slopes
#print axioms PlanarHgas.Quasi.negative_iff_slopes

-- QuasiChartTest.lean
#print axioms PlanarHgas.Quasi.Input.tests_spec

-- QuasiCover.lean
#print axioms PlanarHgas.Quasi.Weight.smooth
#print axioms PlanarHgas.Quasi.Turn.smooth

-- QuasiCriterion.lean
#print axioms PlanarHgas.Quasi.gas_iff_lift
#print axioms PlanarHgas.Quasi.gas_iff_weighted_test
#print axioms PlanarHgas.Quasi.nonrotating_gas
#print axioms PlanarHgas.Quasi.rotating_gas

-- QuasiCubic.lean
#print axioms PlanarHgas.Quasi.cubic_pullback

-- QuasiDecisions.lean
#print axioms PlanarHgas.Quasi.even_weight_centre
#print axioms PlanarHgas.Quasi.Reduction.angular_ne_iff
#print axioms PlanarHgas.Quasi.Reduction.odd_gas
#print axioms PlanarHgas.Quasi.Reduction.rotating_odd_gas
#print axioms PlanarHgas.Quasi.odd_weight_reduction

-- QuasiEstimates.lean
#print axioms PlanarHgas.Quasi.decay_of_lift
#print axioms PlanarHgas.Quasi.growth_of_lift

-- QuasiExample.lean
#print axioms PlanarHgas.Quasi.nil_weights
#print axioms PlanarHgas.Quasi.nil_angular
#print axioms PlanarHgas.Quasi.nil_rotating
#print axioms PlanarHgas.Quasi.nil_periodic
#print axioms PlanarHgas.Quasi.nil_centre
#print axioms PlanarHgas.Quasi.nil_not_gas
#print axioms PlanarHgas.Quasi.nil_counterexample
#print axioms PlanarHgas.Quasi.odd_reduced_field
#print axioms PlanarHgas.Quasi.odd_angular_neg
#print axioms PlanarHgas.Quasi.odd_nilpotent_gas

-- QuasiFamilies.lean
#print axioms PlanarHgas.Quasi.dense_weight
#print axioms PlanarHgas.Quasi.algsum_to_quasi
#print axioms PlanarHgas.Quasi.majority_quasi

-- QuasiFieldData.lean
#print axioms PlanarHgas.Quasi.Input.Data.Valid.correct
#print axioms PlanarHgas.Quasi.Input.Data.rotates_spec
#print axioms PlanarHgas.Quasi.Input.Data.goodRays_spec
#print axioms PlanarHgas.Quasi.Input.Data.even_reject
#print axioms PlanarHgas.Quasi.Input.Data.size_bounds
#print axioms PlanarHgas.Quasi.Input.Data.degree_spec
#print axioms PlanarHgas.Quasi.Input.Data.positions
#print axioms PlanarHgas.Quasi.Input.Data.output_spec

-- QuasiGauge.lean
#print axioms PlanarHgas.Quasi.gauge_continuous
#print axioms PlanarHgas.Quasi.gauge_zero
#print axioms PlanarHgas.Quasi.gauge_pos
#print axioms PlanarHgas.Quasi.gauge_coordinates
#print axioms PlanarHgas.Quasi.gas_of_decay

-- QuasiIntegral.lean
#print axioms PlanarHgas.Quasi.Reduction.integrand_continuous
#print axioms PlanarHgas.Quasi.Reduction.integral_substitution
#print axioms PlanarHgas.Quasi.Reduction.odd_integral
#print axioms PlanarHgas.Quasi.Reduction.odd_integral_neg
#print axioms PlanarHgas.Quasi.Reduction.even_integral
#print axioms PlanarHgas.Quasi.even_turn_zero

-- QuasiJets.lean
#print axioms PlanarHgas.Quasi.nil_linear
#print axioms PlanarHgas.Quasi.odd_linear
#print axioms PlanarHgas.Quasi.nilpotent_linear_parts
#print axioms PlanarHgas.Quasi.odd_matrix
#print axioms PlanarHgas.Quasi.pullback_linear
#print axioms PlanarHgas.Quasi.pullback_degree

-- QuasiLift.lean
#print axioms PlanarHgas.Quasi.polar_lift

-- QuasiParity.lean
#print axioms PlanarHgas.Quasi.reverse_solution
#print axioms PlanarHgas.Quasi.odd_image
#print axioms PlanarHgas.Quasi.factor_pos
#print axioms PlanarHgas.Quasi.Reduction.rotating_iff
#print axioms PlanarHgas.Quasi.Reduction.ray_test_iff

-- QuasiPeriodic.lean
#print axioms PlanarHgas.Quasi.periodic_of_zero_turn

-- QuasiPeriodicTime.lean
#print axioms PlanarHgas.Quasi.full_turn_time
#print axioms PlanarHgas.Quasi.zero_turn_potential
#print axioms PlanarHgas.Quasi.gauge_increment

-- QuasiProjection.lean
#print axioms PlanarHgas.FixedQuasi.project_length
#print axioms PlanarHgas.FixedQuasi.project_length_le
#print axioms PlanarHgas.FixedQuasi.project_digit
#print axioms PlanarHgas.FixedQuasi.project_spec

-- QuasiPullback.lean
#print axioms PlanarHgas.Quasi.Homogeneous.relabel
#print axioms PlanarHgas.Quasi.Reduction.weights
#print axioms PlanarHgas.Quasi.pullback

-- QuasiRay.lean
#print axioms PlanarHgas.Quasi.angle_fixed_from_start
#print axioms PlanarHgas.Quasi.gauge_on_circle
#print axioms PlanarHgas.Quasi.ray_growth

-- QuasiReduction.lean
#print axioms PlanarHgas.Quasi.reduction_of_degree
#print axioms PlanarHgas.Quasi.Reduction.homogeneous
#print axioms PlanarHgas.Quasi.Reduction.angular
#print axioms PlanarHgas.Quasi.Reduction.radial
#print axioms PlanarHgas.Quasi.Reduction.avoids_zero
#print axioms PlanarHgas.Quasi.Reduction.reversible
#print axioms PlanarHgas.Quasi.Reduction.odd_rotating
#print axioms PlanarHgas.Quasi.Reduction.pushforward
#print axioms PlanarHgas.Quasi.rotating_form

-- QuasiResidues.lean
#print axioms PlanarHgas.Quasi.exponent_mod
#print axioms PlanarHgas.Quasi.residues
#print axioms PlanarHgas.Quasi.exponents
#print axioms PlanarHgas.Quasi.Weight.sum
#print axioms PlanarHgas.Quasi.Weight.continuous
#print axioms PlanarHgas.Quasi.Weight.scale
#print axioms PlanarHgas.Quasi.Homogeneous.scale
#print axioms PlanarHgas.Quasi.Weight.factor
#print axioms PlanarHgas.Quasi.Weight.factor_at
#print axioms PlanarHgas.Quasi.Weight.times

-- QuasiRotation.lean
#print axioms PlanarHgas.Quasi.weight_K
#print axioms PlanarHgas.Quasi.weight_N
#print axioms PlanarHgas.Quasi.onS_iff
#print axioms PlanarHgas.Quasi.circle_image
#print axioms PlanarHgas.Quasi.rotating_degree

-- QuasiSize.lean
#print axioms PlanarHgas.Quasi.weight_lt_of_positions
#print axioms PlanarHgas.Quasi.delta_bound
#print axioms PlanarHgas.Quasi.degree_bounds
#print axioms PlanarHgas.Quasi.factor_K_bound
#print axioms PlanarHgas.Quasi.factor_N_bound
#print axioms PlanarHgas.Quasi.rotating_degree_bound

-- QuasiSlots.lean
#print axioms PlanarHgas.Quasi.Input.offsets
#print axioms PlanarHgas.Quasi.Input.offset_spec
#print axioms PlanarHgas.Quasi.Input.slots_count
#print axioms PlanarHgas.Quasi.Input.slots_of_weight
#print axioms PlanarHgas.Quasi.Input.position_weight

-- QuasiSparse.lean
#print axioms PlanarHgas.Quasi.Input.signPow_eq
#print axioms PlanarHgas.Quasi.Input.atPoint_eq
#print axioms PlanarHgas.Quasi.Input.fromList_correct
#print axioms PlanarHgas.Quasi.Input.Correct.weight
#print axioms PlanarHgas.Quasi.Input.value_fromList
#print axioms PlanarHgas.Quasi.Input.Correct.times
#print axioms PlanarHgas.Quasi.Input.value_times
#print axioms PlanarHgas.Quasi.Input.angularForm_eq
#print axioms PlanarHgas.Quasi.Input.radialForm_eq
#print axioms PlanarHgas.Quasi.Input.angularForm_correct
#print axioms PlanarHgas.Quasi.Input.radialForm_correct
#print axioms PlanarHgas.Quasi.Input.chart_eq
#print axioms PlanarHgas.Quasi.Input.chart_length

-- QuasiTurn.lean
#print axioms PlanarHgas.Quasi.exists_covering_turn
#print axioms PlanarHgas.Quasi.exists_periodic_turn
#print axioms PlanarHgas.Quasi.exists_turn
#print axioms PlanarHgas.Quasi.Turn.least_period
#print axioms PlanarHgas.Quasi.exists_rotating_turn

-- QuinticAngle.lean
#print axioms PlanarHgas.quintic_disk_sector
#print axioms PlanarHgas.quintic_deriv_real_pos

-- QuinticChart.lean
#print axioms PlanarHgas.Quintic.P_chart
#print axioms PlanarHgas.Quintic.Q_chart
#print axioms PlanarHgas.Quintic.P_vertical
#print axioms PlanarHgas.Quintic.coefficient_bound
#print axioms PlanarHgas.Quintic.max_coefficient
#print axioms PlanarHgas.Quintic.coefficient_bits

-- QuinticDisk.lean
#print axioms PlanarHgas.quintic_deriv_pos
#print axioms PlanarHgas.quintic_injective
#print axioms PlanarHgas.quintic_disk_test
#print axioms PlanarHgas.quintic_disk_root
#print axioms PlanarHgas.quintic_separable
#print axioms PlanarHgas.quintic_other_roots
#print axioms PlanarHgas.quintic_root_polynomials

-- QuinticExact.lean
#print axioms PlanarHgas.Quintic.degrees
#print axioms PlanarHgas.Quintic.coefficient_width
#print axioms PlanarHgas.Quintic.normalized_turn_not_by_radicals

-- QuinticExpansion.lean
#print axioms PlanarHgas.Quintic.N_eq
#print axioms PlanarHgas.Quintic.M_eq
#print axioms PlanarHgas.Quintic.D_pos
#print axioms PlanarHgas.Quintic.D_eq
#print axioms PlanarHgas.Quintic.A_eq
#print axioms PlanarHgas.Quintic.ratio

-- QuinticFactors.lean
#print axioms PlanarHgas.quintic_degree_over
#print axioms PlanarHgas.quintic_mod_three_coprime
#print axioms PlanarHgas.quintic_mod_three_irreducible
#print axioms PlanarHgas.quintic_integer_irreducible
#print axioms PlanarHgas.quintic_rational_irreducible
#print axioms PlanarHgas.quintic_mod_two_factorization
#print axioms PlanarHgas.quintic_mod_two_quadratic
#print axioms PlanarHgas.quintic_mod_two_cubic
#print axioms PlanarHgas.quintic_mod_two_squarefree
#print axioms PlanarHgas.quintic_mod_three_squarefree

-- QuinticField.lean
#print axioms PlanarHgas.Quintic.kernel_eq
#print axioms PlanarHgas.Quintic.chart_positive
#print axioms PlanarHgas.Quintic.rotates
#print axioms PlanarHgas.Quintic.chart_ratio
#print axioms PlanarHgas.Quintic.exact_turn
#print axioms PlanarHgas.Quintic.exact_gas

-- QuinticGal.lean
#print axioms PlanarHgas.Quintic.quinticRat_eq
#print axioms PlanarHgas.Quintic.irreducible_rat
#print axioms PlanarHgas.Quintic.card_roots
#print axioms PlanarHgas.Quintic.exists_cycle_two_three
#print axioms PlanarHgas.Quintic.exists_cycle_five
#print axioms PlanarHgas.Quintic.gal_action_bijective
#print axioms PlanarHgas.Quintic.gal_not_solvable
#print axioms PlanarHgas.Quintic.root_not_by_radicals
#print axioms PlanarHgas.Quintic.not_by_radicals

-- QuinticGalCycle.lean
#print axioms PlanarHgas.Quintic.cycle_type_of_periods

-- QuinticGalFrob.lean
#print axioms PlanarHgas.Quintic.exists_frob_two
#print axioms PlanarHgas.Quintic.root_reduction_injective
#print axioms PlanarHgas.Quintic.root_periods

-- QuinticRoot.lean
#print axioms PlanarHgas.Quintic.kernel_integral

-- QuinticRounding.lean
#print axioms PlanarHgas.quintic_rounding

-- QuinticScales.lean
#print axioms PlanarHgas.Quintic.coeffs
#print axioms PlanarHgas.Quintic.numerator_scale
#print axioms PlanarHgas.Quintic.denominator_scale

-- QuotientAlgebra.lean
#print axioms PlanarHgas.Newton.mk_remainder
#print axioms PlanarHgas.Newton.rootEvaluation_mk
#print axioms PlanarHgas.Newton.isUnit_iff_evaluation_ne_zero
#print axioms PlanarHgas.Newton.ellClass_mk

-- QuotientApprox.lean
#print axioms PlanarHgas.Newton.approxSum_eq_ellClass
#print axioms PlanarHgas.Newton.approxSum_im_fraction

-- QuotientGaussian.lean
#print axioms PlanarHgas.Newton.quotientIterate_gaussian
#print axioms PlanarHgas.Newton.ellClass_newton_gaussian

-- QuotientGenerators.lean
#print axioms PlanarHgas.Newton.gaussian_root_matrix
#print axioms PlanarHgas.Newton.gaussian_root_entry
#print axioms PlanarHgas.Newton.gaussian_negI_matrix
#print axioms PlanarHgas.Newton.gaussian_negI_entry

-- QuotientMatrix.lean
#print axioms PlanarHgas.Newton.inverse_coordinates
#print axioms PlanarHgas.Newton.gaussianFieldBasis_apply
#print axioms PlanarHgas.Newton.gaussianBasis_apply
#print axioms PlanarHgas.Newton.gaussianQuotient_dimension
#print axioms PlanarHgas.Newton.gaussianBasis_one
#print axioms PlanarHgas.Newton.quotientIterate_matrix

-- QuotientNewton.lean
#print axioms PlanarHgas.Newton.quotientIterate_spec
#print axioms PlanarHgas.Newton.quotientIterate_complex
#print axioms PlanarHgas.Newton.ellClass_newton

-- QuotientOutput.lean
#print axioms PlanarHgas.Newton.gaussian_roots_nonreal
#print axioms PlanarHgas.Newton.approxSum_im_matrix

-- QuotientPolynomial.lean
#print axioms PlanarHgas.Newton.gaussian_polynomial_matrix
#print axioms PlanarHgas.Newton.gaussian_half_matrix

-- QuotientResidue.lean
#print axioms PlanarHgas.Newton.ell_map
#print axioms PlanarHgas.Newton.eval_remainder
#print axioms PlanarHgas.Newton.degree_remainder_lt_card
#print axioms PlanarHgas.Newton.ell_eq_sum_of_splits
#print axioms PlanarHgas.Newton.simple_fractions
#print axioms PlanarHgas.Newton.ell_eq_sum

-- RatSize.lean
#print axioms PlanarHgas.Subdivision.Sized.mono
#print axioms PlanarHgas.Subdivision.Sized.pos
#print axioms PlanarHgas.Subdivision.Sized.of_frac
#print axioms PlanarHgas.Subdivision.Sized.mul
#print axioms PlanarHgas.Subdivision.Sized.inv
#print axioms PlanarHgas.Subdivision.Sized.div
#print axioms PlanarHgas.Subdivision.Sized.add
#print axioms PlanarHgas.Subdivision.Sized.neg
#print axioms PlanarHgas.Subdivision.Sized.sub
#print axioms PlanarHgas.Subdivision.Sized.zero
#print axioms PlanarHgas.Subdivision.Sized.one
#print axioms PlanarHgas.Subdivision.Sized.two
#print axioms PlanarHgas.Subdivision.Sized.pow
#print axioms PlanarHgas.Subdivision.Sized.two_pow

-- RationalIntegral.lean
#print axioms PlanarHgas.ssrDenominator_pos
#print axioms PlanarHgas.ssrQuotient
#print axioms PlanarHgas.ssr_integral_sign

-- RationalResidueDegree.lean
#print axioms PlanarHgas.rational_integral_degree
#print axioms PlanarHgas.rational_residue_degree

-- Ray.lean
#print axioms PlanarHgas.not_stable_of_ray
#print axioms PlanarHgas.unstable_of_neg

-- RayAlgorithm.lean
#print axioms PlanarHgas.GasInput.hasRay_iff_angular
#print axioms PlanarHgas.GasInput.faceStable_spec
#print axioms PlanarHgas.GasInput.bothFaces_spec
#print axioms PlanarHgas.GasInput.reverseCoeffs_spec
#print axioms PlanarHgas.GasInput.raysStable_iff_circleBound
#print axioms PlanarHgas.GasInput.raysStable_spec

-- RayCharts.lean
#print axioms PlanarHgas.RayTest.H_scale
#print axioms PlanarHgas.RayTest.K_scale
#print axioms PlanarHgas.RayTest.circleBound_iff_faces

-- RayJets.lean
#print axioms PlanarHgas.RayTest.local_iff_jets

-- RayNecessity.lean
#print axioms PlanarHgas.nonpos_near_slow_ray
#print axioms PlanarHgas.ray_bound_of_lyapunov

-- RayStability.lean
#print axioms PlanarHgas.lyapunov_of_ray_bound

-- RaySturm.lean
#print axioms PlanarHgas.RayTest.nonpositive_spec
#print axioms PlanarHgas.RayTest.nonpositiveAtZeros_spec
#print axioms PlanarHgas.RayTest.eval_diff
#print axioms PlanarHgas.RayTest.atOrder_spec
#print axioms PlanarHgas.RayTest.dominated_spec

-- RealCertificate.lean
#print axioms PlanarHgas.RealCertificate.holds_weaken
#print axioms PlanarHgas.RealCertificate.equations_length
#print axioms PlanarHgas.RealCertificate.sentence_length
#print axioms PlanarHgas.RealCertificate.equations_iff
#print axioms PlanarHgas.RealCertificate.sentence_spec

-- RelationBisectSize.lean
#print axioms PlanarHgas.TraceTest.label_value_size
#print axioms PlanarHgas.TraceTest.weight_midpoint_size
#print axioms PlanarHgas.TraceTest.weight_count

-- RelationCandidate.lean
#print axioms PlanarHgas.TraceTest.candidate_spec
#print axioms PlanarHgas.TraceTest.small_coeff
#print axioms PlanarHgas.TraceTest.code_bound
#print axioms PlanarHgas.TraceTest.candidate_bound

-- RelationCandidateSize.lean
#print axioms PlanarHgas.TraceTest.weights_zero
#print axioms PlanarHgas.TraceTest.candidate_norm
#print axioms PlanarHgas.TraceTest.candidate_size
#print axioms PlanarHgas.TraceTest.intBlocks_length
#print axioms PlanarHgas.TraceTest.vector_length
#print axioms PlanarHgas.TraceTest.candidate_length

-- RelationLattice.lean
#print axioms PlanarHgas.TraceTest.row_first
#print axioms PlanarHgas.TraceTest.row_last
#print axioms PlanarHgas.TraceTest.code_first
#print axioms PlanarHgas.TraceTest.code_last
#print axioms PlanarHgas.TraceTest.rows_length
#print axioms PlanarHgas.TraceTest.rows_ne_nil
#print axioms PlanarHgas.TraceTest.rows_integral
#print axioms PlanarHgas.TraceTest.row_independent
#print axioms PlanarHgas.TraceTest.rows_independent
#print axioms PlanarHgas.TraceTest.sqLen_row
#print axioms PlanarHgas.TraceTest.rows_bound
#print axioms PlanarHgas.TraceTest.sum_rows
#print axioms PlanarHgas.TraceTest.mem_lattice_iff
#print axioms PlanarHgas.TraceTest.code_mem
#print axioms PlanarHgas.TraceTest.decode_code
#print axioms PlanarHgas.TraceTest.code_decode
#print axioms PlanarHgas.TraceTest.code_injective
#print axioms PlanarHgas.TraceTest.code_zero
#print axioms PlanarHgas.TraceTest.code_ne_zero_iff
#print axioms PlanarHgas.TraceTest.sqLen_code

-- RelationTrial.lean
#print axioms PlanarHgas.TraceTest.small_zero
#print axioms PlanarHgas.TraceTest.trial_eq
#print axioms PlanarHgas.TraceTest.trial_sound
#print axioms PlanarHgas.TraceTest.trial_complete

-- RelationWeights.lean
#print axioms PlanarHgas.TraceTest.weights_error
#print axioms PlanarHgas.TraceTest.weights_bound
#print axioms PlanarHgas.TraceTest.intPoly_eval_ofFn
#print axioms PlanarHgas.TraceTest.weights_error_sum
#print axioms PlanarHgas.TraceTest.weights_total_error

-- RelationWeightsSize.lean
#print axioms PlanarHgas.TraceTest.weightBits_le
#print axioms PlanarHgas.TraceTest.weightPrecision_le
#print axioms PlanarHgas.TraceTest.weightSteps_le
#print axioms PlanarHgas.TraceTest.weight_bisect_size
#print axioms PlanarHgas.TraceTest.weight_approx_size
#print axioms PlanarHgas.TraceTest.weight_power_size
#print axioms PlanarHgas.TraceTest.weights_size
#print axioms PlanarHgas.TraceTest.weights_length
#print axioms PlanarHgas.TraceTest.relationRows_bound
#print axioms PlanarHgas.TraceTest.relation_budget
#print axioms PlanarHgas.TraceTest.relation_basis_size
#print axioms PlanarHgas.TraceTest.basis_length
#print axioms PlanarHgas.TraceTest.relation_basis_length
#print axioms PlanarHgas.TraceTest.candidate_partial_size
#print axioms PlanarHgas.TraceTest.readSummand_relation_size

-- RemainderFrame.lean
#print axioms PlanarHgas.Remainder.initial
#print axioms PlanarHgas.Remainder.Frame.neg_right
#print axioms PlanarHgas.Remainder.Frame.next
#print axioms PlanarHgas.Remainder.Frame.next_pivot_lc
#print axioms PlanarHgas.Remainder.Frame.unique_low

-- RemainderHeight.lean
#print axioms PlanarHgas.Remainder.Chain.length_bound
#print axioms PlanarHgas.Remainder.Chain.shift_first
#print axioms PlanarHgas.Remainder.stageBits_succ
#print axioms PlanarHgas.Remainder.stageBits_mono
#print axioms PlanarHgas.Remainder.Chain.integer_bits

-- RemainderSystem.lean
#print axioms PlanarHgas.Remainder.normalized_height
#print axioms PlanarHgas.Remainder.int_size
#print axioms PlanarHgas.Remainder.normalized_bits

-- ReportedBounds.lean
#print axioms PlanarHgas.BitModel.TuringReduces.timeWith
#print axioms PlanarHgas.BitModel.TimeWith.reduces
#print axioms PlanarHgas.BitModel.TimeWith.eliminate
#print axioms PlanarHgas.BitModel.BPPwithPP.reduces
#print axioms PlanarHgas.BitModel.StrongSignBound.reduces
#print axioms PlanarHgas.BitModel.stronger_if_reported
#print axioms PlanarHgas.BitModel.CountingHierarchy.reduces
#print axioms PlanarHgas.BitModel.counting_via_real_sentences
#print axioms PlanarHgas.BitModel.oracle_barrier

-- Residue.lean
#print axioms PlanarHgas.residue_formula

-- ResidueHeight.lean
#print axioms PlanarHgas.DenseRat.scaled_product
#print axioms PlanarHgas.DenseRat.scaled_product_eq
#print axioms PlanarHgas.DenseRat.scaled_coefficient
#print axioms PlanarHgas.DenseRat.residueBits_mono
#print axioms PlanarHgas.DenseRat.residueMonic_slots
#print axioms PlanarHgas.DenseRat.residueList_bits
#print axioms PlanarHgas.DenseRat.simpleList_residueList_bits
#print axioms PlanarHgas.DenseRat.residueList_listBits
#print axioms PlanarHgas.DenseRat.sepBits_le

-- ResidueLabels.lean
#print axioms PlanarHgas.Newton.imaginary_polynomial

-- ResiduePolynomial.lean
#print axioms PlanarHgas.Newton.residue_polynomial
#print axioms PlanarHgas.Newton.differences_rational
#print axioms PlanarHgas.Newton.differences_degree
#print axioms PlanarHgas.Newton.conj_residue
#print axioms PlanarHgas.Newton.differences_root

-- ResidueScaleHeight.lean
#print axioms PlanarHgas.Newton.integer_of_integral_rat
#print axioms PlanarHgas.Newton.scale_integer
#print axioms PlanarHgas.Newton.difference_scale

-- ReturnRadius.lean
#print axioms PlanarHgas.radius_after_turn

-- RootComparisons.lean
#print axioms PlanarHgas.label_with_polynomial
#print axioms PlanarHgas.polynomial_sum_labels
#print axioms PlanarHgas.kthRootLabel_represents
#print axioms PlanarHgas.kthRootSum_spec

-- RootMultiplicityTest.lean
#print axioms PlanarHgas.PositiveIsolation.weight_spec
#print axioms PlanarHgas.PositiveIsolation.multiplicity_spec
#print axioms PlanarHgas.PositiveIsolation.multiplicity_fp

-- RootRealization.lean
#print axioms PlanarHgas.root_polynomials
#print axioms PlanarHgas.algebraic_realized_within
#print axioms PlanarHgas.algebraic_realized

-- RootRelations.lean
#print axioms PlanarHgas.AlgSum.relationPolynomial_monic
#print axioms PlanarHgas.AlgSum.relationPolynomial_squarefree
#print axioms PlanarHgas.AlgSum.rootProduct_ne_zero
#print axioms PlanarHgas.AlgSum.mem_relationRoots_iff
#print axioms PlanarHgas.AlgSum.one_mem_relationRoots
#print axioms PlanarHgas.AlgSum.label_mem_relationRoots
#print axioms PlanarHgas.AlgSum.relationPolynomial_degree
#print axioms PlanarHgas.AlgSum.relationRoots_card
#print axioms PlanarHgas.AlgSum.relationVector_apply
#print axioms PlanarHgas.AlgSum.relationVector_value
#print axioms PlanarHgas.AlgSum.zero_iff_relation
#print axioms PlanarHgas.AlgSum.zero_iff_relation_system

-- RotatingCentre.lean
#print axioms PlanarHgas.centre_of_zero_turn
#print axioms PlanarHgas.zero_turn_of_periodic

-- RotatingStability.lean
#print axioms PlanarHgas.turn_rate
#print axioms PlanarHgas.rotating_lyapunov_iff

-- Rotation.lean
#print axioms PlanarHgas.angular_orientation
#print axioms PlanarHgas.rotation_potential_period
#print axioms PlanarHgas.rotation_potential

-- RotationPromise.lean
#print axioms PlanarHgas.BitWords.algToHls_nonzero
#print axioms PlanarHgas.Stack.Graph.reduces_nonzero_turn

-- SampleEvalSize.lean
#print axioms PlanarHgas.Subdivision.point_eval_size
#print axioms PlanarHgas.Subdivision.approxIm_size

-- SampleLabel.lean
#print axioms PlanarHgas.Subdivision.approxIm_eq
#print axioms PlanarHgas.Subdivision.baseList_spec
#print axioms PlanarHgas.Subdivision.residueTerm_spec

-- SampleLabelSize.lean
#print axioms PlanarHgas.Subdivision.baseWidth_mono
#print axioms PlanarHgas.Subdivision.endpointWidth_mono
#print axioms PlanarHgas.Subdivision.coeff_le_of_bits
#print axioms PlanarHgas.Subdivision.baseList_size
#print axioms PlanarHgas.Subdivision.labelGap_le
#print axioms PlanarHgas.Subdivision.precision_le
#print axioms PlanarHgas.Subdivision.depth_le
#print axioms PlanarHgas.Subdivision.labelTestCount_le
#print axioms PlanarHgas.Subdivision.candidate_size
#print axioms PlanarHgas.Subdivision.samples_size
#print axioms PlanarHgas.Subdivision.residueTerm_size

-- Scaling.lean
#print axioms PlanarHgas.Segment.rescale
#print axioms PlanarHgas.Scales.lifetime
#print axioms PlanarHgas.scaled_lifetime
#print axioms PlanarHgas.scaled_trajectory
#print axioms PlanarHgas.AttractsFrom.rescale
#print axioms PlanarHgas.local_iff_global_attraction

-- Segments.lean
#print axioms PlanarHgas.Solves.segment
#print axioms PlanarHgas.Segment.solves
#print axioms PlanarHgas.Segment.shorter
#print axioms PlanarHgas.Segment.start
#print axioms PlanarHgas.Segment.finish
#print axioms PlanarHgas.Segment.unique
#print axioms PlanarHgas.Segment.const
#print axioms PlanarHgas.Segment.ne_zero

-- SelectDisk.lean
#print axioms PlanarHgas.DenseRat.simpleList_separable
#print axioms PlanarHgas.DenseRat.simpleList_roots
#print axioms PlanarHgas.DenseRat.sepBits_bound
#print axioms PlanarHgas.DenseRat.widthBits_bound
#print axioms PlanarHgas.DenseRat.selectDisk_width
#print axioms PlanarHgas.DenseRat.disk_distance
#print axioms PlanarHgas.DenseRat.disk_of_width
#print axioms PlanarHgas.DenseRat.selectDisk_spec

-- Semialgebraic.lean
#print axioms PlanarHgas.QE.input_regular
#print axioms PlanarHgas.QE.input_polynomial
#print axioms PlanarHgas.QE.Disc.sign_description
#print axioms PlanarHgas.QE.semialgebraic
#print axioms PlanarHgas.QE.semialgebraic_fractions

-- Separation.lean
#print axioms PlanarHgas.Newton.integer_residue_bound
#print axioms PlanarHgas.Newton.scaled_subset_bound
#print axioms PlanarHgas.Newton.separation

-- SeparationOrbit.lean
#print axioms PlanarHgas.Newton.subset_product_bound
#print axioms PlanarHgas.Newton.upper_degree

-- SeparationScale.lean
#print axioms PlanarHgas.Newton.scale_nonzero
#print axioms PlanarHgas.Newton.scaled_integral
#print axioms PlanarHgas.Newton.scale_bound

-- SharpConvergence.lean
#print axioms PlanarHgas.Newton.sep_sigma0
#print axioms PlanarHgas.Newton.imag_lower
#print axioms PlanarHgas.Newton.derivative_lower
#print axioms PlanarHgas.Newton.numerator_upper
#print axioms PlanarHgas.Newton.newton_margin

-- SharpHermite.lean
#print axioms PlanarHgas.DenseRat.hermite_proper
#print axioms PlanarHgas.DenseRat.hermite_residues

-- SharpSeparation.lean
#print axioms PlanarHgas.Newton.delta_pos
#print axioms PlanarHgas.Newton.delta_integral
#print axioms PlanarHgas.Newton.delta_norm
#print axioms PlanarHgas.Newton.delta_bound

-- ShiftedBlocks.lean
#print axioms PlanarHgas.FixedField.Shifted.U_eq
#print axioms PlanarHgas.FixedField.Shifted.V_eq
#print axioms PlanarHgas.FixedField.Shifted.bits_pos
#print axioms PlanarHgas.FixedField.Shifted.bits_le
#print axioms PlanarHgas.FixedField.Shifted.shift_le_bits
#print axioms PlanarHgas.FixedField.Shifted.disjoint
#print axioms PlanarHgas.FixedField.Shifted.U_lt
#print axioms PlanarHgas.FixedField.Shifted.V_lt
#print axioms PlanarHgas.FixedField.Shifted.Entry.bound
#print axioms PlanarHgas.FixedField.Shifted.slotEntry_eq
#print axioms PlanarHgas.FixedField.Shifted.output_length
#print axioms PlanarHgas.FixedField.Shifted.output_length_le
#print axioms PlanarHgas.FixedField.Shifted.output_digit
#print axioms PlanarHgas.FixedField.Shifted.read_output

-- ShiftedDigits.lean
#print axioms PlanarHgas.FixedField.Shifted.aPos_iff
#print axioms PlanarHgas.FixedField.Shifted.ePos_iff
#print axioms PlanarHgas.FixedField.Shifted.bPos_iff
#print axioms PlanarHgas.FixedField.Shifted.aSquarePos_iff
#print axioms PlanarHgas.FixedField.Shifted.eSquarePos_iff
#print axioms PlanarHgas.FixedField.Shifted.uPos_iff
#print axioms PlanarHgas.FixedField.Shifted.vPos_iff

-- ShiftedDynamics.lean
#print axioms PlanarHgas.FixedField.even_not_centre
#print axioms PlanarHgas.FixedField.Shifted.determinant
#print axioms PlanarHgas.FixedField.Shifted.output_hls
#print axioms PlanarHgas.FixedField.Shifted.output_centre
#print axioms PlanarHgas.FixedField.hlsProject_spec
#print axioms PlanarHgas.FixedField.centreProject_spec

-- ShiftedPosition.lean
#print axioms PlanarHgas.FixedField.Shifted.layout_iff
#print axioms PlanarHgas.FixedField.Shifted.lengthRule_iff
#print axioms PlanarHgas.FixedField.Shifted.signedBit_iff
#print axioms PlanarHgas.FixedField.Shifted.output_bit
#print axioms PlanarHgas.FixedField.hlsProject_length_le
#print axioms PlanarHgas.FixedField.centreProject_length_le
#print axioms PlanarHgas.FixedField.hlsProject_bit
#print axioms PlanarHgas.FixedField.centreProject_bit
#print axioms PlanarHgas.FixedField.majority_iff_not_hls
#print axioms PlanarHgas.FixedField.majority_iff_not_centre

-- ShiftedSupport.lean
#print axioms PlanarHgas.FixedField.Shifted.mark_supported
#print axioms PlanarHgas.FixedField.Shifted.probe_iff

-- Sidon.lean
#print axioms PlanarHgas.sidon_sum
#print axioms PlanarHgas.sidon_diff
#print axioms PlanarHgas.sidon_diff_ne_zero
#print axioms PlanarHgas.threshold_comparison
#print axioms PlanarHgas.no_tie
#print axioms PlanarHgas.shifted_det_identity
#print axioms PlanarHgas.shifted_det_sign
#print axioms PlanarHgas.shifted_det_threshold

-- SignDetermination.lean
#print axioms PlanarHgas.Sturm.sign_counts
#print axioms PlanarHgas.Sturm.sign_determination
#print axioms PlanarHgas.Sturm.twice_sum
#print axioms PlanarHgas.Sturm.sign_determination_twice

-- SignQuery.lean
#print axioms PlanarHgas.posSLP_sign_query
#print axioms PlanarHgas.intsign_query

-- SignSamples.lean
#print axioms PlanarHgas.Sturm.signProduct_ne_zero
#print axioms PlanarHgas.Sturm.signs_eq_of_no_product_root
#print axioms PlanarHgas.Sturm.top_pattern
#print axioms PlanarHgas.Sturm.bot_pattern
#print axioms PlanarHgas.Sturm.sign_samples
#print axioms PlanarHgas.Sturm.realizes_iff_samples

-- SimpleHeight.lean
#print axioms PlanarHgas.DenseRat.trim_length_le
#print axioms PlanarHgas.DenseRat.simpleList_length
#print axioms PlanarHgas.DenseRat.simpleList_degree
#print axioms PlanarHgas.DenseRat.listBits_le_length_mul
#print axioms PlanarHgas.DenseRat.simpleMonic_identity
#print axioms PlanarHgas.DenseRat.simpleBits_mono
#print axioms PlanarHgas.DenseRat.simpleList_bits

-- SingularComparison.lean
#print axioms PlanarHgas.SingularComparison.degree
#print axioms PlanarHgas.SingularComparison.monic
#print axioms PlanarHgas.SingularComparison.eval_det
#print axioms PlanarHgas.SingularComparison.nonneg
#print axioms PlanarHgas.SingularComparison.factor
#print axioms PlanarHgas.SingularComparison.roots
#print axioms PlanarHgas.SingularComparison.pos_count
#print axioms PlanarHgas.SingularComparison.sum_pos
#print axioms PlanarHgas.SingularComparison.algsum
#print axioms PlanarHgas.SingularComparison.field_comparison

-- Slp.lean
#print axioms PlanarHgas.Slp.Program.val_old
#print axioms PlanarHgas.Slp.Program.val_new
#print axioms PlanarHgas.Slp.Program.val_zero
#print axioms PlanarHgas.Slp.Program.keep_zero
#print axioms PlanarHgas.Slp.Program.keep_succ
#print axioms PlanarHgas.Slp.Program.orient_old
#print axioms PlanarHgas.Slp.Program.orient_output
#print axioms PlanarHgas.Slp.Program.appendDigits_old
#print axioms PlanarHgas.Slp.Program.appendDigits_output
#print axioms PlanarHgas.Slp.Program.appendInt_old
#print axioms PlanarHgas.Slp.Program.appendInt_output
#print axioms PlanarHgas.Slp.Program.appendInt_gates

-- SlpApprox.lean
#print axioms PlanarHgas.Newton.iterate_cost
#print axioms PlanarHgas.Newton.approximation_circuit

-- SlpBound.lean
#print axioms PlanarHgas.Newton.approximation_bound
#print axioms PlanarHgas.Newton.bounded_queries
#print axioms PlanarHgas.Newton.integral_programs
#print axioms PlanarHgas.Newton.bounded_field_queries

-- SlpCompile.lean
#print axioms PlanarHgas.Slp.RatOp.emit_old
#print axioms PlanarHgas.Slp.RatOp.emit_correct
#print axioms PlanarHgas.Slp.Circuit.compile_size
#print axioms PlanarHgas.Slp.Circuit.compile_correct
#print axioms PlanarHgas.Slp.Circuit.query_gates
#print axioms PlanarHgas.Slp.Circuit.query_positive
#print axioms PlanarHgas.Slp.Circuit.intsign_positive

-- SlpCost.lean
#print axioms PlanarHgas.Slp.Can.mem
#print axioms PlanarHgas.Slp.Can.one
#print axioms PlanarHgas.Slp.Can.mono
#print axioms PlanarHgas.Slp.Can.weaken
#print axioms PlanarHgas.Slp.Can.gate
#print axioms PlanarHgas.Slp.Can.add
#print axioms PlanarHgas.Slp.Can.sub
#print axioms PlanarHgas.Slp.Can.mul
#print axioms PlanarHgas.Slp.Can.div
#print axioms PlanarHgas.Slp.Can.zero
#print axioms PlanarHgas.Slp.Can.sum
#print axioms PlanarHgas.Slp.Can.share
#print axioms PlanarHgas.Slp.Can.circuit

-- SlpFixedInverse.lean
#print axioms PlanarHgas.Slp.Fixed.pivot_pos
#print axioms PlanarHgas.Slp.Fixed.independent_reduced
#print axioms PlanarHgas.Slp.Fixed.solves_reduced
#print axioms PlanarHgas.Slp.Fixed.recover
#print axioms PlanarHgas.Slp.Fixed.ordered_inverse
#print axioms PlanarHgas.Slp.Fixed.inv_entry

-- SlpGenerators.lean
#print axioms PlanarHgas.Newton.root_cost
#print axioms PlanarHgas.Newton.negI_cost
#print axioms PlanarHgas.Newton.half_cost
#print axioms PlanarHgas.Newton.polynomial_cost

-- SlpIntCost.lean
#print axioms PlanarHgas.Slp.Can.int

-- SlpInverse.lean
#print axioms PlanarHgas.Slp.Independent.pivot
#print axioms PlanarHgas.Slp.independent_of_det
#print axioms PlanarHgas.Slp.inverse_column
#print axioms PlanarHgas.Slp.inv_entry
#print axioms PlanarHgas.Slp.Can.share_inv

-- SlpMatrix.lean
#print axioms PlanarHgas.Slp.Entries.mono
#print axioms PlanarHgas.Slp.Entries.weaken
#print axioms PlanarHgas.Slp.Entries.add
#print axioms PlanarHgas.Slp.Entries.smul
#print axioms PlanarHgas.Slp.Entries.one
#print axioms PlanarHgas.Slp.Entries.sum
#print axioms PlanarHgas.Slp.Entries.mul
#print axioms PlanarHgas.Slp.Entries.share
#print axioms PlanarHgas.Slp.Entries.iterate
#print axioms PlanarHgas.Slp.Entries.pow

-- SlpPair.lean
#print axioms PlanarHgas.Slp.Program.combine_old
#print axioms PlanarHgas.Slp.Program.times_old
#print axioms PlanarHgas.Slp.Program.Represents.add
#print axioms PlanarHgas.Slp.Program.Represents.sub
#print axioms PlanarHgas.Slp.Program.Represents.mul
#print axioms PlanarHgas.Slp.Program.Represents.inv
#print axioms PlanarHgas.Slp.Program.Represents.div

-- SlpQuery.lean
#print axioms PlanarHgas.Slp.Program.squares_old
#print axioms PlanarHgas.Slp.Program.squares_output
#print axioms PlanarHgas.Slp.Program.threshold_old
#print axioms PlanarHgas.Slp.Program.threshold_output
#print axioms PlanarHgas.Slp.Program.query_gates
#print axioms PlanarHgas.Slp.Program.query_output
#print axioms PlanarHgas.Slp.Program.intsign_output
#print axioms PlanarHgas.Slp.Program.query_positive
#print axioms PlanarHgas.Slp.Program.intsign_positive

-- SpaceBuild.lean
#print axioms PlanarHgas.Stack.Build.space
#print axioms PlanarHgas.Stack.SpaceBuild.reindex
#print axioms PlanarHgas.Stack.SpaceBuild.param
#print axioms PlanarHgas.Stack.SpaceBuild.trans
#print axioms PlanarHgas.Stack.SpaceBuild.congr
#print axioms PlanarHgas.Stack.SpaceBuild.parallel
#print axioms PlanarHgas.Stack.SpaceBuild.pair
#print axioms PlanarHgas.Stack.SpaceBuild.append
#print axioms PlanarHgas.Stack.SpaceBuild.loop
#print axioms PlanarHgas.Stack.Graph.pspace_of_space

-- SpaceClassification.lean
#print axioms PlanarHgas.BitModel.posSLP_pspace
#print axioms PlanarHgas.BitModel.hgas_pspace
#print axioms PlanarHgas.BitModel.hls_pspace
#print axioms PlanarHgas.BitModel.centre_pspace
#print axioms PlanarHgas.BitModel.qhgas_pspace
#print axioms PlanarHgas.BitModel.type_pspace
#print axioms PlanarHgas.BitModel.intsign_pspace
#print axioms PlanarHgas.BitModel.algsum_pspace
#print axioms PlanarHgas.BitModel.ssr_pspace

-- SpaceCounting.lean
#print axioms PlanarHgas.BitModel.FP.fs
#print axioms PlanarHgas.BitModel.FS.pair
#print axioms PlanarHgas.BitModel.FS.pre
#print axioms PlanarHgas.BitModel.FS.post
#print axioms PlanarHgas.BitModel.CountingSpace.count
#print axioms PlanarHgas.BitModel.CH.space_on
#print axioms PlanarHgas.BitModel.CH.pspace

-- SpaceMachine.lean
#print axioms PlanarHgas.BitModel.PP.MachineLevel.space
#print axioms PlanarHgas.BitModel.PP.Hierarchy.pspace

-- SpaceOracle.lean
#print axioms PlanarHgas.BitModel.Relative.dtime
#print axioms PlanarHgas.BitModel.OracleLevel.dtime
#print axioms PlanarHgas.BitModel.OracleTime.dtime
#print axioms PlanarHgas.BitModel.dtime_iff_oracleTime
#print axioms PlanarHgas.BitModel.FS.iterate
#print axioms PlanarHgas.BitModel.DTime.fs
#print axioms PlanarHgas.BitModel.DTime.pspace_of_iff
#print axioms PlanarHgas.BitModel.DTime.pspace
#print axioms PlanarHgas.BitModel.OracleTime.pspace_of_iff
#print axioms PlanarHgas.BitModel.OracleTime.pspace

-- SpacePath.lean
#print axioms PlanarHgas.Stack.weight_append
#print axioms PlanarHgas.Stack.Graph.step_growth
#print axioms PlanarHgas.Stack.Graph.iterate_growth
#print axioms PlanarHgas.Stack.Graph.Trace.mono
#print axioms PlanarHgas.Stack.Graph.Trace.trans
#print axioms PlanarHgas.Stack.Graph.Path.trace
#print axioms PlanarHgas.Stack.Graph.Trace.final
#print axioms PlanarHgas.Stack.Cmd.Peak.mono
#print axioms PlanarHgas.Stack.Cmd.Runs.peak
#print axioms PlanarHgas.Stack.Cmd.Peak.seq
#print axioms PlanarHgas.Stack.Cmd.Peak.under
#print axioms PlanarHgas.Stack.Cmd.Peak.control
#print axioms PlanarHgas.Stack.Cmd.Peak.stop
#print axioms PlanarHgas.Stack.Cmd.Peak.again

-- Spin.lean
#print axioms PlanarHgas.spin_angular
#print axioms PlanarHgas.spin_radial
#print axioms PlanarHgas.spin_nonzero
#print axioms PlanarHgas.spinX_homogeneous
#print axioms PlanarHgas.spinY_homogeneous

-- SquareRootSum.lean
#print axioms PlanarHgas.integrable_squareRootSum
#print axioms PlanarHgas.integral_squareRootSum

-- Squares.lean
#print axioms PlanarHgas.Counting.square_expansion
#print axioms PlanarHgas.Counting.sigma_sidon
#print axioms PlanarHgas.Counting.reflected_sidon
#print axioms PlanarHgas.Counting.square_position_injective
#print axioms PlanarHgas.Counting.square_testBit
#print axioms PlanarHgas.Counting.a_sq_testBit
#print axioms PlanarHgas.Counting.e_sq_testBit

-- SsrDirect.lean
#print axioms PlanarHgas.ssrQ_homogeneous
#print axioms PlanarHgas.ssrQ_pos
#print axioms PlanarHgas.ssrP_homogeneous
#print axioms PlanarHgas.ssr_angular_pos
#print axioms PlanarHgas.ssr_direct_degree
#print axioms PlanarHgas.ssr_direct

-- SsrPolynomial.lean
#print axioms PlanarHgas.ssrDenominatorPoly_eval
#print axioms PlanarHgas.ssrDenominatorPoly_ne_zero
#print axioms PlanarHgas.ssrDenominatorPoly_degree
#print axioms PlanarHgas.ssrNumeratorPoly_eval
#print axioms PlanarHgas.ssrNumeratorPoly_degree
#print axioms PlanarHgas.ssr_degree_gap
#print axioms PlanarHgas.ssr_polynomials
#print axioms PlanarHgas.ssr_gas

-- Stack.lean
#print axioms PlanarHgas.Stack.length_pair
#print axioms PlanarHgas.Stack.length_int
#print axioms PlanarHgas.Stack.Computes.congr
#print axioms PlanarHgas.Stack.Computes.cons
#print axioms PlanarHgas.Stack.Computes.cond

-- StackAdd.lean
#print axioms PlanarHgas.Stack.Ripple.size
#print axioms PlanarHgas.Stack.Ripple.sum_spec
#print axioms PlanarHgas.Stack.Ripple.sub_spec
#print axioms PlanarHgas.Stack.Ripple.computes
#print axioms PlanarHgas.Stack.nadd
#print axioms PlanarHgas.Stack.nlt
#print axioms PlanarHgas.Stack.nsub
#print axioms PlanarHgas.Stack.Computes.nadd
#print axioms PlanarHgas.Stack.Computes.nsub
#print axioms PlanarHgas.Stack.Computes.nlt

-- StackApplications.lean
#print axioms PlanarHgas.Stack.Graph.equivalences
#print axioms PlanarHgas.Stack.Graph.algsum_equivalences
#print axioms PlanarHgas.Stack.Graph.odd_weights
#print axioms PlanarHgas.Stack.Graph.even_weights
#print axioms PlanarHgas.Stack.Graph.alg_zero
#print axioms PlanarHgas.Stack.Graph.integral_zero
#print axioms PlanarHgas.Stack.Graph.centre_inP
#print axioms PlanarHgas.Stack.Graph.sign_bounds
#print axioms PlanarHgas.Stack.Graph.algebraic_bounds
#print axioms PlanarHgas.Stack.Graph.real_both
#print axioms PlanarHgas.Stack.Graph.real_bounds
#print axioms PlanarHgas.Stack.Graph.separation_consequences

-- StackBits.lean
#print axioms PlanarHgas.Stack.magnitude_bits
#print axioms PlanarHgas.Stack.bit_value
#print axioms PlanarHgas.Stack.magnitude_cons
#print axioms PlanarHgas.Stack.magnitude_push
#print axioms PlanarHgas.Stack.bits_empty
#print axioms PlanarHgas.Stack.Computes.unaryBool
#print axioms PlanarHgas.Stack.Computes.binaryBool
#print axioms PlanarHgas.Stack.Computes.ternaryBool
#print axioms PlanarHgas.Stack.Computes.isZero
#print axioms PlanarHgas.Stack.Computes.bit
#print axioms PlanarHgas.Stack.number
#print axioms PlanarHgas.Stack.digits

-- StackBlocks.lean
#print axioms PlanarHgas.Stack.Graph.Block.Linked.left
#print axioms PlanarHgas.Stack.Graph.Block.Linked.right
#print axioms PlanarHgas.Stack.Graph.Block.Linked.child
#print axioms PlanarHgas.Stack.Graph.Block.Linked.select
#print axioms PlanarHgas.Stack.Graph.Block.linked

-- StackBound.lean
#print axioms PlanarHgas.Stack.Small.id
#print axioms PlanarHgas.Stack.Small.const
#print axioms PlanarHgas.Stack.Small.le
#print axioms PlanarHgas.Stack.Small.mono
#print axioms PlanarHgas.Stack.Small.reindex
#print axioms PlanarHgas.Stack.Small.add
#print axioms PlanarHgas.Stack.Small.mul
#print axioms PlanarHgas.Stack.Small.trans
#print axioms PlanarHgas.Stack.Small.pair
#print axioms PlanarHgas.Stack.Build.mk'
#print axioms PlanarHgas.Stack.Build.output
#print axioms PlanarHgas.Stack.Build.reindex
#print axioms PlanarHgas.Stack.Build.param
#print axioms PlanarHgas.Stack.Build.id
#print axioms PlanarHgas.Stack.Build.const
#print axioms PlanarHgas.Stack.Build.trans
#print axioms PlanarHgas.Stack.Build.congr
#print axioms PlanarHgas.Stack.Build.outputOp
#print axioms PlanarHgas.Stack.Build.parallel
#print axioms PlanarHgas.Stack.Build.pair
#print axioms PlanarHgas.Stack.Build.append
#print axioms PlanarHgas.Stack.Build.fst
#print axioms PlanarHgas.Stack.Build.snd
#print axioms PlanarHgas.Stack.Build.reverse
#print axioms PlanarHgas.Stack.Build.tail
#print axioms PlanarHgas.Stack.Build.inspect
#print axioms PlanarHgas.Stack.Build.head
#print axioms PlanarHgas.Stack.Build.isEmpty
#print axioms PlanarHgas.Stack.Build.branch

-- StackClassification.lean
#print axioms PlanarHgas.Stack.Graph.polytime_iff
#print axioms PlanarHgas.Stack.Graph.decides_iff
#print axioms PlanarHgas.Stack.Graph.manyOne_iff
#print axioms PlanarHgas.Stack.Graph.equivalent_iff
#print axioms PlanarHgas.Stack.Graph.command_iff
#print axioms PlanarHgas.Stack.Graph.ManyOne.trans
#print axioms PlanarHgas.Stack.Graph.ManyOne.inP
#print axioms PlanarHgas.Stack.Graph.Equivalent.decides
#print axioms PlanarHgas.Stack.Graph.polynomial_time_equivalences
#print axioms PlanarHgas.Stack.Graph.odd_weights_inP
#print axioms PlanarHgas.Stack.Graph.hgas_consequences
#print axioms PlanarHgas.Stack.Graph.posSLP_consequences
#print axioms PlanarHgas.Stack.Graph.real_of_posSLP

-- StackCompile.lean
#print axioms PlanarHgas.Stack.Computes.build
#print axioms PlanarHgas.Stack.Computes.machine

-- StackControl.lean
#print axioms PlanarHgas.Stack.Cmd.Steps.path
#print axioms PlanarHgas.Stack.Cmd.Steps.control
#print axioms PlanarHgas.Stack.Polytime.graph
#print axioms PlanarHgas.Stack.Decides.graph
#print axioms PlanarHgas.Stack.ManyOne.graph

-- StackFold.lean
#print axioms PlanarHgas.Stack.Cmd.call_runs
#print axioms PlanarHgas.Stack.Cmd.foldProgram_runs
#print axioms PlanarHgas.Stack.Build.foldr

-- StackGcd.lean
#print axioms PlanarHgas.Stack.gcd_of_mod
#print axioms PlanarHgas.Stack.gcd
#print axioms PlanarHgas.Stack.Computes.gcd

-- StackInt.lean
#print axioms PlanarHgas.Stack.signed_spec
#print axioms PlanarHgas.Stack.sign
#print axioms PlanarHgas.Stack.natAbs
#print axioms PlanarHgas.Stack.Computes.sign
#print axioms PlanarHgas.Stack.Computes.natAbs
#print axioms PlanarHgas.Stack.Computes.signed
#print axioms PlanarHgas.Stack.Computes.ofNat
#print axioms PlanarHgas.Stack.Computes.ineg
#print axioms PlanarHgas.Stack.intOf
#print axioms PlanarHgas.Stack.ineg
#print axioms PlanarHgas.Stack.iadd
#print axioms PlanarHgas.Stack.isub
#print axioms PlanarHgas.Stack.ilt
#print axioms PlanarHgas.Stack.imul
#print axioms PlanarHgas.Stack.idiv
#print axioms PlanarHgas.Stack.Computes.iadd
#print axioms PlanarHgas.Stack.Computes.isub
#print axioms PlanarHgas.Stack.Computes.imul
#print axioms PlanarHgas.Stack.Computes.idiv
#print axioms PlanarHgas.Stack.Computes.ilt

-- StackMachine.lean
#print axioms PlanarHgas.Stack.Cmd.registers_le
#print axioms PlanarHgas.Stack.Cmd.Steps.length
#print axioms PlanarHgas.Stack.Cmd.weight_nil
#print axioms PlanarHgas.Stack.Cmd.weight_cons
#print axioms PlanarHgas.Stack.Cmd.Steps.growth
#print axioms PlanarHgas.Stack.Cmd.Steps.deterministic
#print axioms PlanarHgas.Stack.Cmd.Runs.mono
#print axioms PlanarHgas.Stack.Cmd.Runs.growth
#print axioms PlanarHgas.Stack.Cmd.Runs.seq
#print axioms PlanarHgas.Stack.Cmd.Runs.under
#print axioms PlanarHgas.Stack.Cmd.Runs.skip
#print axioms PlanarHgas.Stack.Cmd.Runs.new
#print axioms PlanarHgas.Stack.Cmd.Runs.free
#print axioms PlanarHgas.Stack.Cmd.Runs.swap
#print axioms PlanarHgas.Stack.Cmd.Runs.push
#print axioms PlanarHgas.Stack.Cmd.Runs.empty
#print axioms PlanarHgas.Stack.Cmd.Runs.bit
#print axioms PlanarHgas.Stack.Cmd.Runs.done
#print axioms PlanarHgas.Stack.Cmd.Runs.stop
#print axioms PlanarHgas.Stack.Cmd.Runs.again

-- StackMoves.lean
#print axioms PlanarHgas.Stack.Cmd.emit_runs
#print axioms PlanarHgas.Stack.Cmd.erase_runs
#print axioms PlanarHgas.Stack.Cmd.insert_runs
#print axioms PlanarHgas.Stack.Cmd.transfer_runs
#print axioms PlanarHgas.Stack.Cmd.rev_runs
#print axioms PlanarHgas.Stack.Cmd.append_runs
#print axioms PlanarHgas.Stack.Cmd.frame_flat
#print axioms PlanarHgas.Stack.Cmd.join_runs
#print axioms PlanarHgas.Stack.Cmd.separate_runs
#print axioms PlanarHgas.Stack.Cmd.dup_runs

-- StackNat.lean
#print axioms PlanarHgas.Stack.nmul
#print axioms PlanarHgas.Stack.Division.run_eq
#print axioms PlanarHgas.Stack.Division.computes
#print axioms PlanarHgas.Stack.ndiv
#print axioms PlanarHgas.Stack.nmod
#print axioms PlanarHgas.Stack.Computes.nmul
#print axioms PlanarHgas.Stack.Computes.ndiv
#print axioms PlanarHgas.Stack.Computes.nmod

-- StackPath.lean
#print axioms PlanarHgas.Stack.Graph.Path.zero
#print axioms PlanarHgas.Stack.Graph.Path.one
#print axioms PlanarHgas.Stack.Graph.Path.mono
#print axioms PlanarHgas.Stack.Graph.Path.trans
#print axioms PlanarHgas.Stack.Graph.Path.first
#print axioms PlanarHgas.Stack.Graph.Path.final
#print axioms PlanarHgas.Stack.Graph.Path.act
#print axioms PlanarHgas.Stack.Graph.Block.Linked.single_step
#print axioms PlanarHgas.Stack.Graph.Block.Linked.enter
#print axioms PlanarHgas.Stack.Graph.Block.Linked.exit

-- StackPrimitive.lean
#print axioms PlanarHgas.BitModel.code_stream
#print axioms PlanarHgas.BitModel.code_binary
#print axioms PlanarHgas.BitModel.code_append
#print axioms PlanarHgas.BitModel.code_small
#print axioms PlanarHgas.BitModel.Primitive.build

-- StackRat.lean
#print axioms PlanarHgas.Stack.Computes.intSign
#print axioms PlanarHgas.Stack.Computes.divInt
#print axioms PlanarHgas.Stack.Computes.qnum
#print axioms PlanarHgas.Stack.Computes.qden
#print axioms PlanarHgas.Stack.lhs
#print axioms PlanarHgas.Stack.rhs
#print axioms PlanarHgas.Stack.qadd
#print axioms PlanarHgas.Stack.qmul
#print axioms PlanarHgas.Stack.qdiv
#print axioms PlanarHgas.Stack.qlt

-- StackReverse.lean
#print axioms PlanarHgas.Stack.Graph.simulate
#print axioms PlanarHgas.Stack.Graph.Polytime.fp
#print axioms PlanarHgas.Stack.Graph.Decides.runsInP
#print axioms PlanarHgas.Stack.Graph.ManyOne.reduces

-- StackSimulation.lean
#print axioms PlanarHgas.Stack.Polytime.unique
#print axioms PlanarHgas.BitModel.FP.build
#print axioms PlanarHgas.BitModel.FP.machine
#print axioms PlanarHgas.BitModel.FP.raw
#print axioms PlanarHgas.BitModel.FP.polytime
#print axioms PlanarHgas.BitModel.RunsInP.machine
#print axioms PlanarHgas.BitModel.Reduces.machine

-- StackStream.lean
#print axioms PlanarHgas.Stack.stream_nil
#print axioms PlanarHgas.Stack.stream_cons
#print axioms PlanarHgas.Stack.stream_reverse
#print axioms PlanarHgas.Stack.stream_length
#print axioms PlanarHgas.Stack.stream_mem
#print axioms PlanarHgas.Stack.binary_flat
#print axioms PlanarHgas.Stack.Cmd.packBits_runs
#print axioms PlanarHgas.Stack.Cmd.unpackBits_runs
#print axioms PlanarHgas.Stack.Cmd.nonempty_pair
#print axioms PlanarHgas.Stack.Cmd.revStream_runs
#print axioms PlanarHgas.Stack.Build.binary
#print axioms PlanarHgas.Stack.Build.unbinary

-- StackWork.lean
#print axioms PlanarHgas.BitModel.Work.build
#print axioms PlanarHgas.BitModel.Work.machine

-- SturmAlgorithm.lean
#print axioms PlanarHgas.Sturm.value_eq
#print axioms PlanarHgas.Sturm.signQ_eq
#print axioms PlanarHgas.Sturm.ends_eq
#print axioms PlanarHgas.Sturm.run_eq
#print axioms PlanarHgas.Sturm.query_eq
#print axioms PlanarHgas.Sturm.query_spec
#print axioms PlanarHgas.Sturm.poly_one
#print axioms PlanarHgas.Sturm.rootFree_spec
#print axioms PlanarHgas.Sturm.positive_spec
#print axioms PlanarHgas.Sturm.negativeAtRoots_spec

-- SturmCount.lean
#print axioms PlanarHgas.Sturm.twice_one
#print axioms PlanarHgas.Sturm.positive_count
#print axioms PlanarHgas.Sturm.negative_criterion
#print axioms PlanarHgas.Sturm.no_roots_criterion
#print axioms PlanarHgas.Sturm.negative_everywhere

-- SturmIndex.lean
#print axioms PlanarHgas.Sturm.no_common
#print axioms PlanarHgas.Sturm.index_sub_mul
#print axioms PlanarHgas.Sturm.index_add
#print axioms PlanarHgas.Sturm.boundary_cancel
#print axioms PlanarHgas.Sturm.loop_correct

-- SturmInterval.lean
#print axioms PlanarHgas.Sturm.intervalCount_spec
#print axioms PlanarHgas.Sturm.intervalCount_pos
#print axioms PlanarHgas.Sturm.intervalCount_one

-- SturmJumps.lean
#print axioms PlanarHgas.Sturm.top_eventually
#print axioms PlanarHgas.Sturm.bot_eventually
#print axioms PlanarHgas.Sturm.sum_jumps

-- SturmSigns.lean
#print axioms PlanarHgas.Sturm.sgn_zero
#print axioms PlanarHgas.Sturm.sgn_pos
#print axioms PlanarHgas.Sturm.sgn_neg
#print axioms PlanarHgas.Sturm.sgn_mul
#print axioms PlanarHgas.Sturm.sgn_pow
#print axioms PlanarHgas.Sturm.near_nonroot
#print axioms PlanarHgas.Sturm.near_right
#print axioms PlanarHgas.Sturm.near_left
#print axioms PlanarHgas.Sturm.jump_mul
#print axioms PlanarHgas.Sturm.jump_zero
#print axioms PlanarHgas.Sturm.jump_linear
#print axioms PlanarHgas.Sturm.jump_simple

-- SturmTarski.lean
#print axioms PlanarHgas.Sturm.tarski

-- Subdivision.lean
#print axioms PlanarHgas.Subdivision.halfWidth_zero
#print axioms PlanarHgas.Subdivision.halfWidth_succ
#print axioms PlanarHgas.Subdivision.halfWidth_pos
#print axioms PlanarHgas.Subdivision.Inside.norm_le
#print axioms PlanarHgas.Subdivision.Inside.child
#print axioms PlanarHgas.Subdivision.boxes_cover_square
#print axioms PlanarHgas.Subdivision.boxes_cover
#print axioms PlanarHgas.Subdivision.boxes_kept
#print axioms PlanarHgas.Subdivision.boxes_near
#print axioms PlanarHgas.Subdivision.boxes_separated
#print axioms PlanarHgas.Subdivision.boxes_nodup
#print axioms PlanarHgas.Subdivision.packing_bound
#print axioms PlanarHgas.Subdivision.boxes_length

-- SubdivisionBounds.lean
#print axioms PlanarHgas.Subdivision.boxes_eq_filter
#print axioms PlanarHgas.Subdivision.candidates_length
#print axioms PlanarHgas.Subdivision.testCount_le
#print axioms PlanarHgas.Subdivision.candidates_grid
#print axioms PlanarHgas.Subdivision.halfWidth_fits
#print axioms PlanarHgas.Subdivision.OnGrid.fits
#print axioms PlanarHgas.Subdivision.candidates_fits

-- SubsetPolynomial.lean
#print axioms PlanarHgas.Newton.scaledSum_integral
#print axioms PlanarHgas.Newton.subsetPolynomial_integer
#print axioms PlanarHgas.Newton.subset_product_integer

-- SubsetSeparation.lean
#print axioms PlanarHgas.Newton.subset_separation

-- SymmetricIntegral.lean
#print axioms PlanarHgas.SymmetricIntegral.congr
#print axioms PlanarHgas.SymmetricIntegral.const_mul
#print axioms PlanarHgas.SymmetricIntegral.add
#print axioms PlanarHgas.SymmetricIntegral.sub
#print axioms PlanarHgas.SymmetricIntegral.sum
#print axioms PlanarHgas.SymmetricIntegral.ofReal
#print axioms PlanarHgas.SymmetricIntegral.realPart

-- Tangent.lean
#print axioms PlanarHgas.vertical_ne_zero
#print axioms PlanarHgas.chart_rates
#print axioms PlanarHgas.chartB_ne_zero
#print axioms PlanarHgas.chartD_ne_zero
#print axioms PlanarHgas.tangent_substitution

-- TaylorPoint.lean
#print axioms PlanarHgas.Subdivision.embed_re
#print axioms PlanarHgas.Subdivision.embed_im
#print axioms PlanarHgas.Subdivision.embed_eq
#print axioms PlanarHgas.Subdivision.norm2_eq

-- TaylorSeries.lean
#print axioms PlanarHgas.Subdivision.expansion_eq
#print axioms PlanarHgas.Subdivision.term_eq
#print axioms PlanarHgas.Subdivision.keep_spec

-- TaylorTest.lean
#print axioms PlanarHgas.Subdivision.far_coeff
#print axioms PlanarHgas.Subdivision.root_test
#print axioms PlanarHgas.Subdivision.test_root
#print axioms PlanarHgas.Subdivision.disk_test
#print axioms PlanarHgas.Subdivision.test_disk

-- ThresholdExamples.lean
#print axioms PlanarHgas.sqrt_two_threshold
#print axioms PlanarHgas.sqrt_two_comparisons
#print axioms PlanarHgas.quintic_test_values
#print axioms PlanarHgas.quintic_label
#print axioms PlanarHgas.quintic_unique_real_root
#print axioms PlanarHgas.quintic_value
#print axioms PlanarHgas.quintic_comparisons
#print axioms PlanarHgas.quintic_degree
#print axioms PlanarHgas.quintic_field
#print axioms PlanarHgas.quintic_fields

-- TraceRows.lean
#print axioms PlanarHgas.DenseRat.unitTerm_spec
#print axioms PlanarHgas.DenseRat.label_degree
#print axioms PlanarHgas.DenseRat.traceRows_spec
#print axioms PlanarHgas.DenseRat.zeroTest_spec

-- TraceTest.lean
#print axioms PlanarHgas.TraceTest.trace_conjugate
#print axioms PlanarHgas.TraceTest.trace_criterion
#print axioms PlanarHgas.TraceTest.trace_mean
#print axioms PlanarHgas.TraceTest.mean_criterion
#print axioms PlanarHgas.TraceTest.algebraic_criterion

-- Trajectory.lean
#print axioms PlanarHgas.zero_mem_lifetime
#print axioms PlanarHgas.lifetime_down
#print axioms PlanarHgas.Segment.eq_trajectory
#print axioms PlanarHgas.trajectory_zero
#print axioms PlanarHgas.trajectory_segment
#print axioms PlanarHgas.length2_pos
#print axioms PlanarHgas.length2_zero
#print axioms PlanarHgas.norm_le_length2
#print axioms PlanarHgas.length2_le
#print axioms PlanarHgas.stable_iff_lyapunov

-- TurnTime.lean
#print axioms PlanarHgas.angular_lower_bound
#print axioms PlanarHgas.turn_before
#print axioms PlanarHgas.turn_time

-- TurnValues.lean
#print axioms PlanarHgas.rational_turn_realized
#print axioms PlanarHgas.turn_values
#print axioms PlanarHgas.field_to_integral

-- UniformEstimate.lean
#print axioms PlanarHgas.angular_solution
#print axioms PlanarHgas.UniformEstimate.ray
#print axioms PlanarHgas.UniformEstimate.turn
#print axioms PlanarHgas.gas_of_uniform_estimate

-- UpperTerms.lean
#print axioms PlanarHgas.Subdivision.upperTerms_spec
#print axioms PlanarHgas.Subdivision.upperTerms_equiv

-- WeakSquareRoot.lean
#print axioms PlanarHgas.BitWords.ssrEqual_spec
#print axioms PlanarHgas.BitWords.weakToStrict_spec
#print axioms PlanarHgas.BitModel.ssrEqual_fp
#print axioms PlanarHgas.BitModel.weak_reduces_ssr
#print axioms PlanarHgas.BitModel.weak_to_signed

-- Widths.lean
#print axioms PlanarHgas.Counting.a_lt
#print axioms PlanarHgas.Counting.e_lt
#print axioms PlanarHgas.Counting.dvd_high
#print axioms PlanarHgas.Counting.high_lt
#print axioms PlanarHgas.Counting.threshold_block_lt
#print axioms PlanarHgas.Counting.b_lt
#print axioms PlanarHgas.Counting.shifted_blocks
