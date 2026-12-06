/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders
import AlonTarsiPPlus

/-! Run `lake env lean Verify.lean`: prints the main statements, the definitions they rest on, and their axioms.
Every theorem below should depend only on `propext`, `Classical.choice` and `Quot.sound`. -/

-- Definitions (D_n, A_k(N, a) and U_n come from the library `AlonTarsiOrders`)
#print DeterminantFormula.signedLatinCount
#print AlonTarsiOrders.fullLayerPoly
#print AlonTarsiPPlus.FullLayerResidue120
#print AlonTarsiPPlus.FullLayerResidue344
#print AlonTarsiPPlus.AlonTarsiConclusion
#print AlonTarsiPPlus.ChargeMonomial
#print AlonTarsiPPlus.castP
#print AlonTarsiPPlus.vandermonde
#print AlonTarsiPPlus.radialMoment
#print AlonTarsiPPlus.monomialMoment

-- Part I, Lemma 2.4 (integrality of pairings of exponentials)
#print AlonTarsiPPlus.Admissible
#check @AlonTarsiPPlus.pairing_pow_dvd
#print axioms AlonTarsiPPlus.pairing_pow_dvd
-- Part I, Lemma 2.5 (the integer series Φ_m)
#print AlonTarsiPPlus.layerPbar
#print AlonTarsiPPlus.layerQbar
#print AlonTarsiPPlus.phiCoeff
#print AlonTarsiPPlus.integerSeries
#check @AlonTarsiPPlus.sq_factorial_dvd_pairing
#print axioms AlonTarsiPPlus.sq_factorial_dvd_pairing
#check @AlonTarsiPPlus.fullLayer_eq_sum_phiCoeff
#print axioms AlonTarsiPPlus.fullLayer_eq_sum_phiCoeff
#check @AlonTarsiPPlus.exp_mul_integerSeries
#print axioms AlonTarsiPPlus.exp_mul_integerSeries
#check @AlonTarsiPPlus.phiCoeff_small
#print axioms AlonTarsiPPlus.phiCoeff_small
#check @AlonTarsiPPlus.phiCoeff_eq_of_order
#print axioms AlonTarsiPPlus.phiCoeff_eq_of_order
-- Part I, Theorem 2.6 (the scalar criterion) and Proposition 2.1 for every odd m (from AlonTarsiOrders)
#check @AlonTarsiOrders.fullLayer_corollary_zmod
#print axioms AlonTarsiOrders.fullLayer_corollary_zmod
#check @AlonTarsiPPlus.criterion_arith
#print axioms AlonTarsiPPlus.criterion_arith
#check @AlonTarsiPPlus.scalar_criterion
#print axioms AlonTarsiPPlus.scalar_criterion
#check @AlonTarsiPPlus.scalar_criterion_conclusion
#print axioms AlonTarsiPPlus.scalar_criterion_conclusion
-- Part I, Remark 2.7 and the larger offsets of Section 8
#check @AlonTarsiPPlus.exists_prime_add_of_even
#print axioms AlonTarsiPPlus.exists_prime_add_of_even
#check @AlonTarsiPPlus.composite_of_offsets
#print axioms AlonTarsiPPlus.composite_of_offsets
-- Part I, Lemma 6.1 and the arithmetic of Theorem 6.3
#print AlonTarsiPPlus.momentSeriesCoeff
#print AlonTarsiPPlus.gPoly
#print AlonTarsiPPlus.wFunctional
#check @AlonTarsiPPlus.factorial_dvd_radialMoment_pow
#print axioms AlonTarsiPPlus.factorial_dvd_radialMoment_pow
#check @AlonTarsiPPlus.momentSeriesCoeff_integral
#print axioms AlonTarsiPPlus.momentSeriesCoeff_integral
#print axioms AlonTarsiPPlus.gPoly_coeff_zero
#check @AlonTarsiPPlus.criterion_from_moments
#print axioms AlonTarsiPPlus.criterion_from_moments
-- Part I, Section 7: the table for m = 3 from the closed form of Φ_3
#print AlonTarsiPPlus.phiThree
#check @AlonTarsiPPlus.phiThree_series
#print axioms AlonTarsiPPlus.phiThree_series
#print axioms AlonTarsiPPlus.phiThree_small
#check @AlonTarsiPPlus.table_three
#print axioms AlonTarsiPPlus.table_three
#print axioms AlonTarsiPPlus.sumT_five
#print axioms AlonTarsiPPlus.sumT_seven
#print axioms AlonTarsiPPlus.sumT_eleven

-- Schur–Weyl duality (ported from the ATLAS project, see the header of External/SchurWeyl.lean)
#check @MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory.symAction_range_eq_centralizer_glAction
#print axioms MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory.symAction_range_eq_centralizer_glAction
#check @MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory.glAction_range_eq_centralizer_symAction
#print axioms MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory.glAction_range_eq_centralizer_symAction
-- The first fundamental theorem for GL(V): tensor form in coordinates, polynomial form for a generic pair
#check @AlonTarsiPPlus.fft_coord
#print axioms AlonTarsiPPlus.fft_coord
#print AlonTarsiPPlus.genAct
#print AlonTarsiPPlus.contr
#check @AlonTarsiPPlus.gen_invariant_mem_span
#print axioms AlonTarsiPPlus.gen_invariant_mem_span
#check @AlonTarsiPPlus.netVal_mem
#print axioms AlonTarsiPPlus.netVal_mem
-- Part I, Lemma 4.1 (radial evaluation): definitions
#print AlonTarsiPPlus.altMat
#print AlonTarsiPPlus.Ymat
#print AlonTarsiPPlus.Y'mat
#print AlonTarsiPPlus.pairAct
#print AlonTarsiPPlus.IsPairInvariant
#print AlonTarsiPPlus.pPow
#print AlonTarsiPPlus.canonVal
#print AlonTarsiPPlus.canon
#print AlonTarsiPPlus.lap
#print AlonTarsiPPlus.radialL
#print AlonTarsiPPlus.cpairW
#print AlonTarsiPPlus.Cpair
#print AlonTarsiPPlus.radMomK
#print AlonTarsiPPlus.radialFunctionalK
-- Part I, Lemma 4.1 (a)
#check @AlonTarsiPPlus.lemma_4_1_a
#print axioms AlonTarsiPPlus.lemma_4_1_a
#check @AlonTarsiPPlus.invariant_eq_aeval
#print axioms AlonTarsiPPlus.invariant_eq_aeval
#check @AlonTarsiPPlus.canon_pPow
#print axioms AlonTarsiPPlus.canon_pPow
#check @AlonTarsiPPlus.expand_two_injective
#print axioms AlonTarsiPPlus.expand_two_injective
#check @AlonTarsiPPlus.pairAlg_invariant
#print axioms AlonTarsiPPlus.pairAlg_invariant
-- Part I, Lemma 4.1 (b), with equation (4.2) and Γ(p_a, p_b)
#check @AlonTarsiPPlus.lemma_4_1_b
#print axioms AlonTarsiPPlus.lemma_4_1_b
#check @AlonTarsiPPlus.lap_pPow
#print axioms AlonTarsiPPlus.lap_pPow
#check @AlonTarsiPPlus.gam_pPow
#print axioms AlonTarsiPPlus.gam_pPow
#check @AlonTarsiPPlus.radialL_psum
#print axioms AlonTarsiPPlus.radialL_psum
-- Part I, Lemma 4.1 (c), the radial identity R_r(L h) = deg(h) R_r(h), and Z_r > 0
#check @AlonTarsiPPlus.lemma_4_1_c
#print axioms AlonTarsiPPlus.lemma_4_1_c
#check @AlonTarsiPPlus.cpair_mul_normalisingConstant
#print axioms AlonTarsiPPlus.cpair_mul_normalisingConstant
#check @AlonTarsiPPlus.radMomK_radialL
#print axioms AlonTarsiPPlus.radMomK_radialL
#check @AlonTarsiPPlus.radialFunctionalK_map
#print axioms AlonTarsiPPlus.radialFunctionalK_map
#check @AlonTarsiPPlus.normalisingConstant_pos
#print axioms AlonTarsiPPlus.normalisingConstant_pos

-- Theorem 1.1 (given the residues of A(n)/p)
#check @AlonTarsiPPlus.alonTarsi_add_seven
#print axioms AlonTarsiPPlus.alonTarsi_add_seven
#check @AlonTarsiPPlus.alonTarsi_ten_orders
#print axioms AlonTarsiPPlus.alonTarsi_ten_orders
#print axioms AlonTarsiPPlus.alonTarsi_120
#print axioms AlonTarsiPPlus.alonTarsi_146
#print axioms AlonTarsiPPlus.alonTarsi_188
#print axioms AlonTarsiPPlus.alonTarsi_206
#print axioms AlonTarsiPPlus.alonTarsi_218
#print axioms AlonTarsiPPlus.alonTarsi_248
#print axioms AlonTarsiPPlus.alonTarsi_290
#print axioms AlonTarsiPPlus.alonTarsi_300
#print axioms AlonTarsiPPlus.alonTarsi_324
#print axioms AlonTarsiPPlus.alonTarsi_344
-- Theorem 1.1 from Theorem 3.11 (b) (a hypothesis) and the computed values W_p(P*) of Section 4
#print AlonTarsiPPlus.MomentIdentity
#check @AlonTarsiPPlus.fullLayer_modEq_of_wSeven
#print axioms AlonTarsiPPlus.fullLayer_modEq_of_wSeven
#check @AlonTarsiPPlus.fullLayerResidues_of_wSeven
#print axioms AlonTarsiPPlus.fullLayerResidues_of_wSeven
#check @AlonTarsiPPlus.alonTarsi_ten_orders_of_wSeven
#print axioms AlonTarsiPPlus.alonTarsi_ten_orders_of_wSeven
-- The printed numbers of Section 4 and Section A.4
#print AlonTarsiPPlus.Consistent
#print axioms AlonTarsiPPlus.table_consistent
#print axioms AlonTarsiPPlus.arithmetic_113
#print axioms AlonTarsiPPlus.smallCases_113
#print axioms AlonTarsiPPlus.normalisingConstant_four_value

-- Part I, Propositions 2.1 and 2.2 for m = 7
#check @AlonTarsiPPlus.ladder_congruence
#print axioms AlonTarsiPPlus.ladder_congruence
#check @AlonTarsiPPlus.small_counts
#print axioms AlonTarsiPPlus.small_counts
#print axioms AlonTarsiPPlus.fullLayer_eval_one_eq_zero

-- Lemma 3.5 (singleton rows)
#check @AlonTarsiPPlus.singleton_rows
#print axioms AlonTarsiPPlus.singleton_rows
#print axioms AlonTarsiPPlus.singletonRowTable_aL_aR
#print axioms AlonTarsiPPlus.singleton_rows_i
#print axioms AlonTarsiPPlus.singleton_rows_ii
#print axioms AlonTarsiPPlus.singleton_rows_iii
#print axioms AlonTarsiPPlus.singleton_rows_iv
#print axioms AlonTarsiPPlus.singleton_free_rows

-- Section 3.6: Diag (3.7) and the moment series H_P (3.8)
#print AlonTarsiPPlus.diag
#print AlonTarsiPPlus.diagPoly
#print AlonTarsiPPlus.momentHPoly
#print AlonTarsiPPlus.momentH
#check @AlonTarsiPPlus.momentHPoly_eq_sum
#print axioms AlonTarsiPPlus.momentHPoly_eq_sum
-- Lemma 3.12 (a): the coefficients of H_μ (3.10), with Part I, Lemma 4.2 (scaling)
#print AlonTarsiPPlus.weightM
#print AlonTarsiPPlus.gCoeff
#check @AlonTarsiPPlus.coeff_momentH
#print axioms AlonTarsiPPlus.coeff_momentH
#check @AlonTarsiPPlus.radialMoment_eOne_pow_mul
#print axioms AlonTarsiPPlus.radialMoment_eOne_pow_mul
#check @AlonTarsiPPlus.radialMomentQ_coeff_scaling
#print axioms AlonTarsiPPlus.radialMomentQ_coeff_scaling
-- Lemma 3.12 (b): H_μ has integer coefficients
#check @AlonTarsiPPlus.factorial_dvd_weightM
#print axioms AlonTarsiPPlus.factorial_dvd_weightM
#print AlonTarsiPPlus.hInt
#check @AlonTarsiPPlus.coeff_momentH_eq_hInt
#print axioms AlonTarsiPPlus.coeff_momentH_eq_hInt

-- Theorem 3.13: the functional W_p (3.11) and the criterion for p + 7
#print AlonTarsiPPlus.hCoeffLin
#print AlonTarsiPPlus.wSeq
#print AlonTarsiPPlus.wSeven
#check @AlonTarsiPPlus.hCoeffLin_rat
#print axioms AlonTarsiPPlus.hCoeffLin_rat
#check @AlonTarsiPPlus.wSeven_rat
#print axioms AlonTarsiPPlus.wSeven_rat
#check @AlonTarsiPPlus.wSeven_map
#print axioms AlonTarsiPPlus.wSeven_map
#check @AlonTarsiPPlus.wSeven_congr
#print axioms AlonTarsiPPlus.wSeven_congr
#check @AlonTarsiPPlus.wSeven_int_eq
#print axioms AlonTarsiPPlus.wSeven_int_eq
#check @AlonTarsiPPlus.criterion_seven
#print axioms AlonTarsiPPlus.criterion_seven
-- Part I, Lemma 4.3 for r = 4: Z_4 = 3009871872000, and p ∤ Z_4 for p > 7
#check @AlonTarsiPPlus.normalisingConstant_four
#print axioms AlonTarsiPPlus.normalisingConstant_four
#print axioms AlonTarsiPPlus.prime_not_dvd_normalisingConstant_four

-- Lemma A.8: the factorials in the coefficients of H_μ modulo p
#print AlonTarsiPPlus.weightQuot
#print AlonTarsiPPlus.unitPart
#check @AlonTarsiPPlus.weightQuot_dvd
#print axioms AlonTarsiPPlus.weightQuot_dvd
#check @AlonTarsiPPlus.weightQuot_modP
#print axioms AlonTarsiPPlus.weightQuot_modP
#check @AlonTarsiPPlus.weightQuot_modP_of_modEq
#print axioms AlonTarsiPPlus.weightQuot_modP_of_modEq
#print axioms AlonTarsiPPlus.factorial_dvd_radialMoment

-- Proposition A.7: the gradient identity (A.4)
#print AlonTarsiPPlus.gradientForm
#check @AlonTarsiPPlus.gradient_identity
#print axioms AlonTarsiPPlus.gradient_identity
#print axioms AlonTarsiPPlus.gradientForm_two_two
#print axioms AlonTarsiPPlus.gradientForm_two_three
#print axioms AlonTarsiPPlus.gradientForm_three_three
#print axioms AlonTarsiPPlus.sum_pderiv_esymm
#print axioms AlonTarsiPPlus.sum_X_mul_pderiv_esymm

-- Lemma A.9: interpolation on a lower set
#print AlonTarsiPPlus.newtonPoly
#check @AlonTarsiPPlus.eq_of_eval_gridPoint
#print axioms AlonTarsiPPlus.eq_zero_of_eval_gridPoint
#print axioms AlonTarsiPPlus.eq_of_eval_gridPoint
#print axioms AlonTarsiPPlus.isMonicBelow_newtonPoly

-- Not in the paper: the p-adic compensation, an earlier form of the criterion (kept in the library)
#print AlonTarsiPPlus.MomentShape
#check @AlonTarsiPPlus.MomentShape.boundary_compensation
#print axioms AlonTarsiPPlus.MomentShape.boundary_compensation
#print axioms AlonTarsiPPlus.MomentShape.compensated_add_smul
#print axioms AlonTarsiPPlus.MomentShape.second_digit_seven
#print axioms AlonTarsiPPlus.MomentShape.boundary_compensation_radialShift
#print axioms AlonTarsiPPlus.MomentShape.second_digit_seven_Z4
#print axioms AlonTarsiPPlus.MomentShape.direct_contraction
#print axioms AlonTarsiPPlus.factorialWeight_mul_unitParts
#print axioms AlonTarsiPPlus.unipotent_120

-- The Alon-Tarsi conjecture at orders 26, 94 and 118: definitions
#print LatinSquare.IsLatin
#print DeterminantFormula.signedLatinCount
#print DeterminantFormula.alonTarsiNumber
#print AlonTarsiOrders.alonTarsiEvenOdd
#print AlonTarsiOrders.unipotentSignedCount
#print AlonTarsiOrders.kurepaSum
#print AlonTarsiOrders.fullLayerPoly
#print AlonTarsiOrders.FullLayerResidue94
#print AlonTarsiOrders.FullLayerResidue118

-- Theorem 1.1, Corollary 1.2, Theorem 1.3 (given the residues), Janssen's identity
#check @AlonTarsiOrders.unipotentSignedCount_add_three
#print axioms AlonTarsiOrders.unipotentSignedCount_add_three
#check @AlonTarsiOrders.theoremFiveSix
#print axioms AlonTarsiOrders.theoremFiveSix
#check @AlonTarsiOrders.alonTarsi_add_three_uncond
#print axioms AlonTarsiOrders.alonTarsi_add_three_uncond
#check @AlonTarsiOrders.alonTarsi_26
#print axioms AlonTarsiOrders.alonTarsi_26
#check @AlonTarsiOrders.alonTarsiEvenOdd_26_ne_zero
#print axioms AlonTarsiOrders.alonTarsiEvenOdd_26_ne_zero
#check @AlonTarsiOrders.alonTarsiEvenOdd_94_ne_zero
#print axioms AlonTarsiOrders.alonTarsiEvenOdd_94_ne_zero
#check @AlonTarsiOrders.alonTarsiEvenOdd_118_ne_zero
#print axioms AlonTarsiOrders.alonTarsiEvenOdd_118_ne_zero
#print axioms AlonTarsiOrders.alonTarsi_ninetyFour
#print axioms AlonTarsiOrders.alonTarsi_oneHundredEighteen
#print axioms AlonTarsiOrders.unipotentSignedCount_modEq_two
#check @AlonTarsiOrders.janssen_sign_identity
#print axioms AlonTarsiOrders.janssen_sign_identity
#print axioms AlonTarsiOrders.alonTarsiEvenOdd_eq
#print axioms AlonTarsiOrders.signedLatinCount_eq_zero_of_odd

-- Sections 2 to 7 and Appendix A
#print axioms AlonTarsiOrders.Multidigraph.circuitPoly_eq_mul_deleteArc
#print axioms AlonTarsiOrders.circuitPolyLoops_eq
#print axioms AlonTarsiOrders.coeff_det_pow
#print axioms AlonTarsiOrders.circuitPolyStar_eq_mul_ladderPoly
#print axioms AlonTarsiOrders.diagSignedCount_eq_ladderPoly
#print axioms DeterminantFormula.ldf_signedLatinCount_eq_alonTarsi
#print axioms AlonTarsiOrders.signedLatinCount_eq_unipotent
#print axioms AlonTarsiOrders.circuitPolyLoops_add_modEq
#print axioms AlonTarsiOrders.map_circuitPolyLoops_prime
#print axioms AlonTarsiOrders.pow_dvd_map_ladderPoly_add
#print axioms AlonTarsiOrders.ladderPoly_eval_modEq
#print axioms AlonTarsiOrders.ladderPoly_eval_neg_eq
#print axioms AlonTarsiOrders.natCast_sq_mul_card_isArborescence_eq_det_fin
#print axioms AlonTarsiOrders.det_smul_one_sub_outLaplacian
#print axioms AlonTarsiOrders.lambdaSumW_arcSet
#print axioms AlonTarsiOrders.pairSum_eq_ladderS
#print axioms AlonTarsiOrders.ladderS_eq_leibniz
#print axioms AlonTarsiOrders.leibnizSum_eq_coeff
#print axioms AlonTarsiOrders.ladderPoly_add_three_eval_neg_two
#print axioms AlonTarsiOrders.ladderPoly_fullLayer_zmod
#print axioms AlonTarsiOrders.ladderPoly_fullLayer_modEq
#print axioms AlonTarsiOrders.fullLayer_eval_one
#print axioms AlonTarsiOrders.fullLayer_derivative
#print axioms AlonTarsiOrders.fullLayer_latin
#print axioms AlonTarsiOrders.fullLayer_corollary
#print axioms AlonTarsiOrders.fullLayer_corollary_exact
#print axioms AlonTarsiOrders.pairing_formula
#print axioms AlonTarsiOrders.fullLayer_pairing
#print axioms AlonTarsiOrders.fullLayer_congruence
#print axioms AlonTarsiOrders.prime_dvd_fullLayer
#print axioms AlonTarsiOrders.signedLatinCount_add_five
#print axioms AlonTarsiOrders.ladderPoly_eval_modEq_two
