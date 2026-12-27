import RobustSPR
import SPR.Foundation.Basic
import SPR.N7.EndpointCertificate.BernsteinTensorTactic
import SPR.N7.DirectEndTerminalComparison
import SPR.N7.DirectLastFirstPoleReadout
import SPR.N7.DirectLastHeadCaps
import SPR.N7.DirectLastRegularGeometry
import SPR.N7.DirectLastActualChord
import SPR.N7.OriginLastActualChord
import SPR.N7.LastWordEvenWitnessMotion
import SPR.N7.LastWordEvenMotionTransport
import SPR.N7.LastWordPhysicalResidualRecovery
import SPR.N7.LastWordZeroConstantEarlySquare
import SPR.N7.LastWordZeroConstantWitnesses
import SPR.N7.DirectEndLongWindow
import SPR.N7.OriginLastCompensationFromJets
import SPR.N7.OriginLastSmallWindow
import SPR.N7.LastWordZeroConstantNormalizedPoles
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.PrivateName

/-!
# Public signatures, proof dependencies and transitive axiom audit

This entry also imports the compatibility module and the standalone tensor tactic.
-/

#check SPR.IntervalQuinticN5_3.counterexample_with_finite_witness
#print axioms SPR.IntervalQuinticN5_3.counterexample_with_finite_witness
#check SPR.General.Direct.monicExact
#print axioms SPR.General.Direct.monicExact
#check SPR.General.Direct.variableLeadingExact
#print axioms SPR.General.Direct.variableLeadingExact
#check SPR.General.Direct.realExactIff
#print axioms SPR.General.Direct.realExactIff
#check SPR.General.transport_monic
#print axioms SPR.General.transport_monic

-- Exact normalization and sparse counterexamples at prescribed positions.
#check SPR.General.Direct.projectiveEquivalence
#print axioms SPR.General.Direct.projectiveEquivalence
#check SPR.General.Direct.normalizedSpread
#print axioms SPR.General.Direct.normalizedSpread
#check SPR.General.Direct.recoverFrozen
#print axioms SPR.General.Direct.recoverFrozen
#check SPR.General.Direct.sameMarginals
#print axioms SPR.General.Direct.sameMarginals
#check SPR.General.Direct.stableMarginals
#print axioms SPR.General.Direct.stableMarginals
#check SPR.General.Direct.marginalThreshold
#print axioms SPR.General.Direct.marginalThreshold
#check SPR.General.Direct.marginalCount
#print axioms SPR.General.Direct.marginalCount
#check SPR.General.Direct.marginalSupport
#print axioms SPR.General.Direct.marginalSupport
#check SPR.General.Direct.marginalExamples
#print axioms SPR.General.Direct.marginalExamples
#check SPR.General.Direct.stableMarginalExamples
#print axioms SPR.General.Direct.stableMarginalExamples
#check SPR.General.Direct.successfulSupport
#print axioms SPR.General.Direct.successfulSupport
#check SPR.General.Direct.failedSupport
#print axioms SPR.General.Direct.failedSupport
#check SPR.General.Direct.parityProper
#print axioms SPR.General.Direct.parityProper
#check SPR.General.WideBoxes.RawBox.proper_pair
#print axioms SPR.General.WideBoxes.RawBox.proper_pair
#check SPR.General.Direct.failureCounts
#print axioms SPR.General.Direct.failureCounts
#check SPR.General.Direct.tenNotNecessary
#print axioms SPR.General.Direct.tenNotNecessary
#check SPR.General.Direct.threshold
#print axioms SPR.General.Direct.threshold
#check SPR.General.Direct.evenRawOfNextMonic
#print axioms SPR.General.Direct.evenRawOfNextMonic
#check SPR.General.Direct.evenPositions
#print axioms SPR.General.Direct.evenPositions
#check SPR.General.Direct.evenTail
#print axioms SPR.General.Direct.evenTail
#check SPR.General.Direct.fixedSequence
#print axioms SPR.General.Direct.fixedSequence
#check SPR.General.Direct.eventualCount
#print axioms SPR.General.Direct.eventualCount
#check SPR.General.Direct.eventualThreshold
#print axioms SPR.General.Direct.eventualThreshold
#check SPR.General.Direct.oddException
#print axioms SPR.General.Direct.oddException
#check SPR.General.Direct.rationalWitness
#print axioms SPR.General.Direct.rationalWitness
#check SPR.General.Direct.fourNumerators
#print axioms SPR.General.Direct.fourNumerators
#check SPR.General.Direct.essentialContacts
#print axioms SPR.General.Direct.essentialContacts
#check SPR.General.Direct.twoNumerators
#print axioms SPR.General.Direct.twoNumerators
#check SPR.General.Direct.fixedFactorCriterion
#print axioms SPR.General.Direct.fixedFactorCriterion
#check SPR.General.Direct.singleFactorRepair
#print axioms SPR.General.Direct.singleFactorRepair
#check SPR.General.Direct.uniformFactorRepair
#print axioms SPR.General.Direct.uniformFactorRepair
#check SPR.General.Direct.prescribedPole
#print axioms SPR.General.Direct.prescribedPole
#check SPR.General.Direct.signedPole
#print axioms SPR.General.Direct.signedPole
#check SPR.General.Direct.poleCount
#print axioms SPR.General.Direct.poleCount
#check SPR.General.Direct.factorComparison
#print axioms SPR.General.Direct.factorComparison
#check SPR.General.Prescribed.no_end
#print axioms SPR.General.Prescribed.no_end
#check SPR.General.Direct.poleInterval
#print axioms SPR.General.Direct.poleInterval
#check SPR.General.Direct.poleEndpoints
#print axioms SPR.General.Direct.poleEndpoints
#check SPR.General.Direct.adjacentPole
#print axioms SPR.General.Direct.adjacentPole
#check SPR.General.Prescribed.adaptive
#print axioms SPR.General.Prescribed.adaptive
#check SPR.General.Essential.Paired.necessary
#print axioms SPR.General.Essential.Paired.necessary
#check SPR.General.Direct.finiteFailure
#print axioms SPR.General.Direct.finiteFailure
#check SPR.General.Direct.robustFailure
#print axioms SPR.General.Direct.robustFailure
#check SPR.General.Direct.minimalFailure
#print axioms SPR.General.Direct.minimalFailure
#check SPR.General.Direct.transition
#print axioms SPR.General.Direct.transition
#check SPR.General.WideBoxes.RawBox.Proper.negative
#print axioms SPR.General.WideBoxes.RawBox.Proper.negative
#check SPR.General.WideBoxes.RawBox.cut_threshold
#print axioms SPR.General.WideBoxes.RawBox.cut_threshold
#check SPR.General.WideBoxes.RawBox.outer_negative
#print axioms SPR.General.WideBoxes.RawBox.outer_negative
#check SPR.General.FailureCount.even_succ
#print axioms SPR.General.FailureCount.even_succ
#check SPR.General.Direct.twoDirections
#print axioms SPR.General.Direct.twoDirections
#check SPR.General.WideBoxes.RawBox.solved_iff_separate
#print axioms SPR.General.WideBoxes.RawBox.solved_iff_separate
#check SPR.General.Direct.endPair
#print axioms SPR.General.Direct.endPair
#check SPR.General.Direct.adjacentCriterion
#print axioms SPR.General.Direct.adjacentCriterion
#check SPR.General.Direct.adjacentTail
#print axioms SPR.General.Direct.adjacentTail
#check SPR.General.Direct.rawSmallOrders
#print axioms SPR.General.Direct.rawSmallOrders
#check SPR.N6.Direct.general_of_sextic
#print axioms SPR.N6.Direct.general_of_sextic
#check SPR.N5.Direct.variableLeading
#print axioms SPR.N5.Direct.variableLeading
#check SPR.N5.Direct.fixedConstant
#print axioms SPR.N5.Direct.fixedConstant
#check SPR.N5.Direct.fixedLeader
#print axioms SPR.N5.Direct.fixedLeader
#check SPR.N5.Direct.fixedFourth
#print axioms SPR.N5.Direct.fixedFourth
#check SPR.N5.Direct.fixedLinear
#print axioms SPR.N5.Direct.fixedLinear
#check SPR.N5.Direct.quarticMinimum
#print axioms SPR.N5.Direct.quarticMinimum
#check SPR.N5.Direct.fixedLinearProper
#print axioms SPR.N5.Direct.fixedLinearProper
#check SPR.N5.Direct.quarticSupport
#print axioms SPR.N5.Direct.quarticSupport
#check SPR.N5.Direct.zeroSupport
#print axioms SPR.N5.Direct.zeroSupport
#check SPR.General.Interface.bound
#print axioms SPR.General.Interface.bound
#check SPR.N5.Direct.maximalSextic
#print axioms SPR.N5.Direct.maximalSextic
#check SPR.N5.Saturation.shift_endpoint
#print axioms SPR.N5.Saturation.shift_endpoint
#check SPR.N5.Direct.interfaceRatio
#print axioms SPR.N5.Direct.interfaceRatio
#check SPR.N9.Direct.separatedPositions
#print axioms SPR.N9.Direct.separatedPositions
#check SPR.N9.Direct.separatedSuccess
#print axioms SPR.N9.Direct.separatedSuccess
#check SPR.N9.Separated.stable
#print axioms SPR.N9.Separated.stable
#check SPR.N9.Separated.support_eq
#print axioms SPR.N9.Separated.support_eq
#check SPR.N9.Separated.realizes
#print axioms SPR.N9.Separated.realizes
#check SPR.N9.Separated.strong
#print axioms SPR.N9.Separated.strong
#check SPR.N5.FixedFirst.required
#print axioms SPR.N5.FixedFirst.required
#check SPR.N5.FixedFirst.required_high
#print axioms SPR.N5.FixedFirst.required_high
#check SPR.N5.Block.necessary
#print axioms SPR.N5.Block.necessary
#check SPR.General.WideBoxes.RawBox.pad_leading
#print axioms SPR.General.WideBoxes.RawBox.pad_leading
#check SPR.General.Regular.chain_of_failure
#print axioms SPR.General.Regular.chain_of_failure
#check SPR.General.Regular.Tests.count
#print axioms SPR.General.Regular.Tests.count
#check SPR.N7.variableLeading
#print axioms SPR.N7.variableLeading
#check SPR.General.Direct.rawThroughSeven
#print axioms SPR.General.Direct.rawThroughSeven
#check SPR.General.Direct.properThroughFour
#print axioms SPR.General.Direct.properThroughFour
#check SPR.General.Direct.degreeThreshold
#print axioms SPR.General.Direct.degreeThreshold
#check SPR.General.Direct.forcedConstant
#print axioms SPR.General.Direct.forcedConstant
#check SPR.General.Direct.forcedDegree
#print axioms SPR.General.Direct.forcedDegree
#check SPR.General.Direct.coefficientSeries
#print axioms SPR.General.Direct.coefficientSeries
#check SPR.General.Constant.direction
#print axioms SPR.General.Constant.direction
#check SPR.General.Constant.sequence
#print axioms SPR.General.Constant.sequence
#check SPR.N6.Two.rejects
#print axioms SPR.N6.Two.rejects
#check SPR.General.Direct.realEndpoints
#print axioms SPR.General.Direct.realEndpoints
#check SPR.General.Direct.recoverBox
#print axioms SPR.General.Direct.recoverBox
#check SPR.General.Direct.recoverAt
#print axioms SPR.General.Direct.recoverAt
#check SPR.General.Direct.sampleCount
#print axioms SPR.General.Direct.sampleCount
#check SPR.General.Direct.sparseRecovery
#print axioms SPR.General.Direct.sparseRecovery
#check SPR.General.Recovery.lower
#print axioms SPR.General.Recovery.lower
#check SPR.General.Recovery.anchors
#print axioms SPR.General.Recovery.anchors
#check SPR.General.Recovery.low_sample
#print axioms SPR.General.Recovery.low_sample
#check SPR.General.Recovery.same_iff
#print axioms SPR.General.Recovery.same_iff
#check SPR.General.Direct.threeFrozen
#print axioms SPR.General.Direct.threeFrozen
#check SPR.General.Direct.quarticCriterion
#print axioms SPR.General.Direct.quarticCriterion
#check SPR.General.Direct.oddSlope
#print axioms SPR.General.Direct.oddSlope
#check SPR.General.QuarticLift.transfer
#print axioms SPR.General.QuarticLift.transfer
#check SPR.General.QuarticLift.success
#print axioms SPR.General.QuarticLift.success
#check SPR.General.QuarticLift.contacts
#print axioms SPR.General.QuarticLift.contacts
#check SPR.General.QuarticLift.strict_inside
#print axioms SPR.General.QuarticLift.strict_inside
#check SPR.General.Direct.fixedGridPositions
#print axioms SPR.General.Direct.fixedGridPositions
#check SPR.General.Direct.strictGrid
#print axioms SPR.General.Direct.strictGrid
#check SPR.General.Direct.positionCriterion
#print axioms SPR.General.Direct.positionCriterion
#check SPR.General.Split.Least.classify
#print axioms SPR.General.Split.Least.classify
#check SPR.General.RealBox.Stable.normalize
#print axioms SPR.General.RealBox.Stable.normalize
#check SPR.General.Direct.not_V
#print axioms SPR.General.Direct.not_V
#check SPR.General.Direct.orderBoundary
#print axioms SPR.General.Direct.orderBoundary
#check SPR.General.RawFailsAt.ends
#print axioms SPR.General.RawFailsAt.ends
#check SPR.General.RawFailsAt.mirror
#print axioms SPR.General.RawFailsAt.mirror
#check SPR.General.FailureCount.leading
#print axioms SPR.General.FailureCount.leading
#check SPR.General.WideBoxes.RawBox.solved_iff_flip
#print axioms SPR.General.WideBoxes.RawBox.solved_iff_flip
#check SPR.N3.raw
#print axioms SPR.N3.raw
#check SPR.N5.Direct.general_of_quintic
#print axioms SPR.N5.Direct.general_of_quintic
#check SPR.General.failsAt_iff_fixed
#print axioms SPR.General.failsAt_iff_fixed
#check SPR.General.RawFailsAt.mono
#print axioms SPR.General.RawFailsAt.mono
#check SPR.General.WideBoxes.RawBox.both_parities
#print axioms SPR.General.WideBoxes.RawBox.both_parities
#check SPR.General.WideBoxes.RawBox.synthesis_of_fixed
#print axioms SPR.General.WideBoxes.RawBox.synthesis_of_fixed
#check SPR.General.Pole.tail
#print axioms SPR.General.Pole.tail
#check SPR.General.Pole.translate
#print axioms SPR.General.Pole.translate
#check SPR.N11.Direct.translated
#print axioms SPR.N11.Direct.translated
#check SPR.General.FailsAt.add_leader
#print axioms SPR.General.FailsAt.add_leader
#check SPR.General.Direct.withMovingLeader
#print axioms SPR.General.Direct.withMovingLeader
#check SPR.N10.Sparse.counterexample
#print axioms SPR.N10.Sparse.counterexample
#check SPR.N10.Sparse.counterexample_of_support
#print axioms SPR.N10.Sparse.counterexample_of_support
#check SPR.N10.Sparse.counterexample_of_count
#print axioms SPR.N10.Sparse.counterexample_of_count
#check SPR.N11.Direct.seed
#print axioms SPR.N11.Direct.seed
#check SPR.N11.Direct.fourPositions
#print axioms SPR.N11.Direct.fourPositions
#check SPR.N11.Direct.counterexample_of_count
#print axioms SPR.N11.Direct.counterexample_of_count

-- The leading coefficient varies here. The monic problem is separate.
#check SPR.N9.FreeLeading.counterexample
#print axioms SPR.N9.FreeLeading.counterexample
#check SPR.N9.FreeLeading.excludes_both
#print axioms SPR.N9.FreeLeading.excludes_both
#check SPR.N9.FreeLeading.counterexample_of_count
#print axioms SPR.N9.FreeLeading.counterexample_of_count

-- Full nonic synthesis, its exact end-coefficient form and the two sharp thresholds.
#check SPR.N9.robustSPRExact
#print axioms SPR.N9.robustSPRExact
#check SPR.N9.robustSPR
#print axioms SPR.N9.robustSPR
#check SPR.General.Direct.orderClassification
#print axioms SPR.General.Direct.orderClassification

-- First-loss equivalences, nonic subcases and kernel-checked table.
#check SPR.General.Loss.active_of_failure
#print axioms SPR.General.Loss.active_of_failure
#check SPR.General.Loss.not_P_iff_alternating
#print axioms SPR.General.Loss.not_P_iff_alternating
#check SPR.General.Loss.failure_iff_given_weak
#print axioms SPR.General.Loss.failure_iff_given_weak
#check SPR.General.Loss.exists_strict_of_no_alternation
#print axioms SPR.General.Loss.exists_strict_of_no_alternation
#check SPR.General.Loss.Alternating.escape
#print axioms SPR.General.Loss.Alternating.escape
#check SPR.General.Loss.Reference.capacity
#print axioms SPR.General.Loss.Reference.capacity
#check SPR.N9.fixedParity
#print axioms SPR.N9.fixedParity
#check SPR.N9.properSubbox
#print axioms SPR.N9.properSubbox
#check SPR.N9.twoWeakDirections
#print axioms SPR.N9.twoWeakDirections
#check SPR.N9.twoStrictCorners
#print axioms SPR.N9.twoStrictCorners
#check SPR.N9.Variance.price_bound
#print axioms SPR.N9.Variance.price_bound
#check SPR.N9.Variance.common_price
#print axioms SPR.N9.Variance.common_price
#check SPR.N9.Realization.accepted
#print axioms SPR.N9.Realization.accepted
#check SPR.N9.initial_count
#print axioms SPR.N9.initial_count
#check SPR.N9.weakFailureIff
#print axioms SPR.N9.weakFailureIff
#check SPR.N9.initialFailureIff
#print axioms SPR.N9.initialFailureIff
#check SPR.N9.Exchange.count
#print axioms SPR.N9.Exchange.count
#check SPR.N9.Outer.count
#print axioms SPR.N9.Outer.count
#check SPR.N9.Triple.count
#print axioms SPR.N9.Triple.count
#check SPR.N9.Mirror.count
#print axioms SPR.N9.Mirror.count
#check SPR.N9.weakAfterChordsIff
#print axioms SPR.N9.weakAfterChordsIff
#check SPR.N9.afterChordsIff
#print axioms SPR.N9.afterChordsIff
#check SPR.N9.Tangent.count
#print axioms SPR.N9.Tangent.count
#check SPR.N9.Windows.count
#print axioms SPR.N9.Windows.count
#check SPR.N9.doubleEndpoint
#print axioms SPR.N9.doubleEndpoint
#check SPR.N9.afterEndpointsIff
#print axioms SPR.N9.afterEndpointsIff
#check SPR.N9.Center.count
#print axioms SPR.N9.Center.count
#check SPR.N9.Outside.count
#print axioms SPR.N9.Outside.count
#check SPR.N9.afterExteriorIff
#print axioms SPR.N9.afterExteriorIff
#check SPR.N9.Head.count
#print axioms SPR.N9.Head.count
#check SPR.N9.afterHeadIff
#print axioms SPR.N9.afterHeadIff
#check SPR.N9.Crown.count
#print axioms SPR.N9.Crown.count
#check SPR.N9.afterCrownIff
#print axioms SPR.N9.afterCrownIff
#check SPR.N9.Pair55.count
#print axioms SPR.N9.Pair55.count
#check SPR.N9.afterPair55Iff
#print axioms SPR.N9.afterPair55Iff
#check SPR.N9.DoubleFour.count
#print axioms SPR.N9.DoubleFour.count
#check SPR.N9.afterDoubleFourIff
#print axioms SPR.N9.afterDoubleFourIff
#check SPR.N9.Short.count
#print axioms SPR.N9.Short.count
#check SPR.N9.afterShortIff
#print axioms SPR.N9.afterShortIff
#check SPR.N9.Arc.count
#print axioms SPR.N9.Arc.count
#check SPR.N9.afterArcIff
#print axioms SPR.N9.afterArcIff
#check SPR.N9.Prism.count
#print axioms SPR.N9.Prism.count
#check SPR.N9.afterPrismIff
#print axioms SPR.N9.afterPrismIff
#check SPR.N9.Span.count
#print axioms SPR.N9.Span.count
#check SPR.N9.afterSpanIff
#print axioms SPR.N9.afterSpanIff
#check SPR.N9.Diagonal.count
#print axioms SPR.N9.Diagonal.count
#check SPR.N9.afterDiagonalIff
#print axioms SPR.N9.afterDiagonalIff
#check SPR.N9.Relay.count
#print axioms SPR.N9.Relay.count
#check SPR.N9.afterRelayIff
#print axioms SPR.N9.afterRelayIff
#check SPR.N9.Opposed.count
#print axioms SPR.N9.Opposed.count
#check SPR.N9.afterOpposedIff
#print axioms SPR.N9.afterOpposedIff
#check SPR.N9.Roof.count
#print axioms SPR.N9.Roof.count
#check SPR.N9.afterRoofIff
#print axioms SPR.N9.afterRoofIff
#check SPR.N9.Return.count
#print axioms SPR.N9.Return.count
#check SPR.N9.afterReturnIff
#print axioms SPR.N9.afterReturnIff
#check SPR.General.Loss.before_first
#print axioms SPR.General.Loss.before_first
#check SPR.General.Loss.odd_stable_of_interlacing
#print axioms SPR.General.Loss.odd_stable_of_interlacing
#check SPR.N9.Transport.stable
#print axioms SPR.N9.Transport.stable
#check SPR.N9.Transport.strong
#print axioms SPR.N9.Transport.strong
#check SPR.N9.Transport.orientation
#print axioms SPR.N9.Transport.orientation
#check SPR.N9.translatedLayer
#print axioms SPR.N9.translatedLayer
#check SPR.N9.Limit.Run.retained
#print axioms SPR.N9.Limit.Run.retained
#check SPR.N9.Limit.Run.strictMono
#print axioms SPR.N9.Limit.Run.strictMono
#check SPR.N9.Limit.Run.preserved
#print axioms SPR.N9.Limit.Run.preserved
#check SPR.N9.Limit.Run.between_C
#print axioms SPR.N9.Limit.Run.between_C
#check SPR.N9.Limit.Run.mass_pos
#print axioms SPR.N9.Limit.Run.mass_pos
#check SPR.N9.Limit.Run.balance
#print axioms SPR.N9.Limit.Run.balance
#check SPR.N9.Limit.Run.model
#print axioms SPR.N9.Limit.Run.model
#check SPR.N9.Limit.last_digits
#print axioms SPR.N9.Limit.last_digits
#check SPR.N9.Limit.count
#print axioms SPR.N9.Limit.count
#check SPR.N9.afterLimitIff
#print axioms SPR.N9.afterLimitIff
#check SPR.N9.lastWordModel
#print axioms SPR.N9.lastWordModel
#check SPR.N9.Split.Scale.Positive.symmetric
#print axioms SPR.N9.Split.Scale.Positive.symmetric
#check SPR.N9.Split.Scale.Positive.gain_sharp
#print axioms SPR.N9.Split.Scale.Positive.gain_sharp
#check SPR.N9.Split.Scale.Positive.second
#print axioms SPR.N9.Split.Scale.Positive.second
#check SPR.N9.Split.Pair.valid
#print axioms SPR.N9.Split.Pair.valid
#check SPR.N9.Split.whole_band
#print axioms SPR.N9.Split.whole_band
#check SPR.N9.lastWordGain
#print axioms SPR.N9.lastWordGain
#check SPR.N9.Pencil.Move.project
#print axioms SPR.N9.Pencil.Move.project
#check SPR.N9.Pencil.raw
#print axioms SPR.N9.Pencil.raw
#check SPR.N9.Pencil.joint
#print axioms SPR.N9.Pencil.joint
#check SPR.N9.Pencil.Middle.factor
#print axioms SPR.N9.Pencil.Middle.factor
#check SPR.N9.lastWordPrice
#print axioms SPR.N9.lastWordPrice
#check SPR.N9.lastWordCoupled
#print axioms SPR.N9.lastWordCoupled
#check SPR.N9.Pencil.Correction.increase
#print axioms SPR.N9.Pencil.Correction.increase
#check SPR.N9.Descent.FrameBound.fifth
#print axioms SPR.N9.Descent.FrameBound.fifth
#check SPR.N9.Descent.drop
#print axioms SPR.N9.Descent.drop
#check SPR.N9.Secant.Peak.chain
#print axioms SPR.N9.Secant.Peak.chain
#check SPR.N9.Secant.budget
#print axioms SPR.N9.Secant.budget
#check SPR.N9.lastWordSecant
#print axioms SPR.N9.lastWordSecant
#check SPR.N9.Shoulder.impossible
#print axioms SPR.N9.Shoulder.impossible
#check SPR.N9.Shoulder.count
#print axioms SPR.N9.Shoulder.count
#check SPR.N9.afterShoulderIff
#print axioms SPR.N9.afterShoulderIff
#check SPR.N9.afterShoulderLimitIff
#print axioms SPR.N9.afterShoulderLimitIff
#check SPR.N9.Spur.Coordinates.radius
#print axioms SPR.N9.Spur.Coordinates.radius
#check SPR.N9.Laurent.Frame.exclude
#print axioms SPR.N9.Laurent.Frame.exclude
#check SPR.N9.Laurent.impossible
#print axioms SPR.N9.Laurent.impossible
#check SPR.N9.Laurent.count
#print axioms SPR.N9.Laurent.count
#check SPR.N9.afterLaurentIff
#print axioms SPR.N9.afterLaurentIff
#check SPR.N9.afterLaurentLimitIff
#print axioms SPR.N9.afterLaurentLimitIff
#check SPR.N8.TailPeak.Point.threshold
#print axioms SPR.N8.TailPeak.Point.threshold
#check SPR.N9.Spaced.estimates
#print axioms SPR.N9.Spaced.estimates
#check SPR.N9.Spaced.largeCase
#print axioms SPR.N9.Spaced.largeCase
#check SPR.N9.Slant.Axis.short
#print axioms SPR.N9.Slant.Axis.short
#check SPR.N9.Slant.negative
#print axioms SPR.N9.Slant.negative
#check SPR.N9.Initial.Cone.bound
#print axioms SPR.N9.Initial.Cone.bound
#check SPR.N9.Initial.impossible
#print axioms SPR.N9.Initial.impossible
#check SPR.N9.Initial.count
#print axioms SPR.N9.Initial.count
#check SPR.N9.afterInitialIff
#print axioms SPR.N9.afterInitialIff
#check SPR.N9.afterInitialLimitIff
#print axioms SPR.N9.afterInitialLimitIff
#check SPR.N9.Trident.span
#print axioms SPR.N9.Trident.span
#check SPR.N9.Trident.harmonic
#print axioms SPR.N9.Trident.harmonic
#check SPR.N9.Trident.distance
#print axioms SPR.N9.Trident.distance
#check SPR.N9.Secant.Peak.decompose
#print axioms SPR.N9.Secant.Peak.decompose
#check SPR.N9.lastWordSecantReserve
#print axioms SPR.N9.lastWordSecantReserve
#check SPR.N9.Trident.impossible
#print axioms SPR.N9.Trident.impossible
#check SPR.N9.Trident.count
#print axioms SPR.N9.Trident.count
#check SPR.N9.afterTridentIff
#print axioms SPR.N9.afterTridentIff
#check SPR.N9.afterTridentLimitIff
#print axioms SPR.N9.afterTridentLimitIff
#check SPR.N9.Anchor.lower
#print axioms SPR.N9.Anchor.lower
#check SPR.N9.Anchor.cap
#print axioms SPR.N9.Anchor.cap
#check SPR.N9.Anchor.Frame.price_identity
#print axioms SPR.N9.Anchor.Frame.price_identity
#check SPR.N9.Anchor.Frame.discount
#print axioms SPR.N9.Anchor.Frame.discount
#check SPR.N9.Anchor.impossible
#print axioms SPR.N9.Anchor.impossible
#check SPR.N9.Anchor.count
#print axioms SPR.N9.Anchor.count
#check SPR.N9.afterAnchorIff
#print axioms SPR.N9.afterAnchorIff
#check SPR.N9.afterAnchorLimitIff
#print axioms SPR.N9.afterAnchorLimitIff
#check SPR.N9.Cross.double
#print axioms SPR.N9.Cross.double
#check SPR.N9.Cross.Half.impossible
#print axioms SPR.N9.Cross.Half.impossible
#check SPR.N9.Cross.Domain.surplus
#print axioms SPR.N9.Cross.Domain.surplus
#check SPR.N9.Cross.impossible
#print axioms SPR.N9.Cross.impossible
#check SPR.N9.Cross.count
#print axioms SPR.N9.Cross.count
#check SPR.N9.afterCrossIff
#print axioms SPR.N9.afterCrossIff
#check SPR.N9.afterCrossLimitIff
#print axioms SPR.N9.afterCrossLimitIff
#check SPR.N9.Tariff.close
#print axioms SPR.N9.Tariff.close
#check SPR.N9.FourthPair.Tail.exclude
#print axioms SPR.N9.FourthPair.Tail.exclude
#check SPR.N9.Seven.Stage.exclude
#print axioms SPR.N9.Seven.Stage.exclude
#check SPR.N9.Seven.impossible
#print axioms SPR.N9.Seven.impossible
#check SPR.N9.Seven.count
#print axioms SPR.N9.Seven.count
#check SPR.N9.afterSevenIff
#print axioms SPR.N9.afterSevenIff
#check SPR.N9.afterSevenLimitIff
#print axioms SPR.N9.afterSevenLimitIff
#check SPR.N9.Quartet.Shape.scalar
#print axioms SPR.N9.Quartet.Shape.scalar
#check SPR.N9.Quartet.Plot.growth
#print axioms SPR.N9.Quartet.Plot.growth
#check SPR.N9.Quartet.Model.impossible
#print axioms SPR.N9.Quartet.Model.impossible
#check SPR.N9.Quartet.impossible
#print axioms SPR.N9.Quartet.impossible
#check SPR.N9.Quartet.count
#print axioms SPR.N9.Quartet.count
#check SPR.N9.afterQuartetIff
#print axioms SPR.N9.afterQuartetIff
#check SPR.N9.afterQuartetLimitIff
#print axioms SPR.N9.afterQuartetLimitIff
#check SPR.N9.Minor.Site.opposite
#print axioms SPR.N9.Minor.Site.opposite
#check SPR.N9.Minor.Site.det
#print axioms SPR.N9.Minor.Site.det
#check SPR.N9.Minor.impossible
#print axioms SPR.N9.Minor.impossible
#check SPR.N9.Minor.count
#print axioms SPR.N9.Minor.count
#check SPR.N9.afterMinorIff
#print axioms SPR.N9.afterMinorIff
#check SPR.N9.afterMinorLimitIff
#print axioms SPR.N9.afterMinorLimitIff
#check SPR.N9.SplitGain.allocate
#print axioms SPR.N9.SplitGain.allocate
#check SPR.N9.SplitGain.Frame.resolution
#print axioms SPR.N9.SplitGain.Frame.resolution
#check SPR.N9.Billing.Site.less
#print axioms SPR.N9.Billing.Site.less
#check SPR.N9.Narrow.Price.certified
#print axioms SPR.N9.Narrow.Price.certified
#check SPR.N9.Billing.Site.original_neg
#print axioms SPR.N9.Billing.Site.original_neg
#check SPR.N9.Billing.Site.clear_price
#print axioms SPR.N9.Billing.Site.clear_price
#check SPR.N9.Narrow.one_side
#print axioms SPR.N9.Narrow.one_side
#check SPR.N9.Narrow.impossible
#print axioms SPR.N9.Narrow.impossible
#check SPR.N9.Narrow.count
#print axioms SPR.N9.Narrow.count
#check SPR.N9.afterNarrowIff
#print axioms SPR.N9.afterNarrowIff
#check SPR.N9.afterNarrowLimitIff
#print axioms SPR.N9.afterNarrowLimitIff
#check SPR.N9.Beam.View.demand
#print axioms SPR.N9.Beam.View.demand
#check SPR.N9.Beam.View.Δlimit
#print axioms SPR.N9.Beam.View.Δlimit
#check SPR.N9.Beam.View.weights
#print axioms SPR.N9.Beam.View.weights
#check SPR.N9.Beam.View.fourth_rate
#print axioms SPR.N9.Beam.View.fourth_rate
#check SPR.N9.Beam.one_side
#print axioms SPR.N9.Beam.one_side
#check SPR.N9.Beam.impossible
#print axioms SPR.N9.Beam.impossible
#check SPR.N9.Beam.count
#print axioms SPR.N9.Beam.count
#check SPR.N9.afterBeamIff
#print axioms SPR.N9.afterBeamIff
#check SPR.N9.afterBeamLimitIff
#print axioms SPR.N9.afterBeamLimitIff
#check SPR.N9.Bend.Shape.block
#print axioms SPR.N9.Bend.Shape.block
#check SPR.N9.Bend.Layout.impossible
#print axioms SPR.N9.Bend.Layout.impossible
#check SPR.N9.Bend.Pair.two_thirds
#print axioms SPR.N9.Bend.Pair.two_thirds
#check SPR.N9.Bend.one_side
#print axioms SPR.N9.Bend.one_side
#check SPR.N9.Bend.cover
#print axioms SPR.N9.Bend.cover
#check SPR.N9.Bend.Fan.rising
#print axioms SPR.N9.Bend.Fan.rising
#check SPR.N9.Bend.Fan.strict_test
#print axioms SPR.N9.Bend.Fan.strict_test
#check SPR.N9.Bend.Fan.true_root
#print axioms SPR.N9.Bend.Fan.true_root
#check SPR.N9.Bend.Fan.full_cost
#print axioms SPR.N9.Bend.Fan.full_cost
#check SPR.N9.Bend.Fan.to_five
#print axioms SPR.N9.Bend.Fan.to_five
#check SPR.N9.Bend.Terminal.impossible
#print axioms SPR.N9.Bend.Terminal.impossible
#check SPR.N9.Bend.reduction
#print axioms SPR.N9.Bend.reduction
#check SPR.N9.afterBendIff
#print axioms SPR.N9.afterBendIff
#check SPR.N9.Floor.Source.impossible
#print axioms SPR.N9.Floor.Source.impossible
#check SPR.N9.Floor.Data.impossible
#print axioms SPR.N9.Floor.Data.impossible
#check SPR.N9.Bend.Five.impossible
#print axioms SPR.N9.Bend.Five.impossible
#check SPR.N9.Bend.Fan.product_floor
#print axioms SPR.N9.Bend.Fan.product_floor
#check SPR.N9.Bend.four_bound
#print axioms SPR.N9.Bend.four_bound
#check SPR.N9.RatioCost.Chart.mono
#print axioms SPR.N9.RatioCost.Chart.mono
#check SPR.N9.RatioCost.Cap.both
#print axioms SPR.N9.RatioCost.Cap.both
#check SPR.N9.RatioCost.Chart.move
#print axioms SPR.N9.RatioCost.Chart.move
#check SPR.N9.RatioCost.Shift.fee_shift
#print axioms SPR.N9.RatioCost.Shift.fee_shift
#check SPR.N9.Bend.Fan.actual_bill
#print axioms SPR.N9.Bend.Fan.actual_bill
#check SPR.N9.Bend.Fan.fourth_read
#print axioms SPR.N9.Bend.Fan.fourth_read
#check SPR.N9.Bend.Fan.actual_factor
#print axioms SPR.N9.Bend.Fan.actual_factor
#check SPR.N9.Bend.Fan.necessary
#print axioms SPR.N9.Bend.Fan.necessary
#check SPR.N9.Twin.Nest.compare
#print axioms SPR.N9.Twin.Nest.compare
#check SPR.N9.Twin.Nest.inside
#print axioms SPR.N9.Twin.Nest.inside
#check SPR.N9.Twin.Joint.shrink
#print axioms SPR.N9.Twin.Joint.shrink
#check SPR.N9.Twin.central
#print axioms SPR.N9.Twin.central
#check SPR.N9.Twin.reduced
#print axioms SPR.N9.Twin.reduced
#check SPR.N9.Twin.linked
#print axioms SPR.N9.Twin.linked
#check SPR.N9.Plane.prefix_bound
#print axioms SPR.N9.Plane.prefix_bound
#check SPR.N9.Plane.Data.Tests.joint
#print axioms SPR.N9.Plane.Data.Tests.joint
#check SPR.N9.Plane.Data.Tests.ends
#print axioms SPR.N9.Plane.Data.Tests.ends
#check SPR.N9.Plane.Data.bound3
#print axioms SPR.N9.Plane.Data.bound3
#check SPR.N9.Plane.Data.balance
#print axioms SPR.N9.Plane.Data.balance
#check SPR.N9.Plane.Data.Tests.bridge
#print axioms SPR.N9.Plane.Data.Tests.bridge
#check SPR.N9.Plane.Data.Tests.tilted
#print axioms SPR.N9.Plane.Data.Tests.tilted
#check SPR.N9.Plane.Data.Tests.gain
#print axioms SPR.N9.Plane.Data.Tests.gain
#check SPR.N9.LowJet.support
#print axioms SPR.N9.LowJet.support
#check SPR.N9.Plane.Data.Tests.large_p
#print axioms SPR.N9.Plane.Data.Tests.large_p
#check SPR.N9.Plane.Data.Tests.inflate
#print axioms SPR.N9.Plane.Data.Tests.inflate
#check SPR.N9.Jump.Range.exclude
#print axioms SPR.N9.Jump.Range.exclude
#check SPR.N9.Plane.Data.Tests.high
#print axioms SPR.N9.Plane.Data.Tests.high
#check SPR.N9.Plane.Data.Tests.projected
#print axioms SPR.N9.Plane.Data.Tests.projected
#check SPR.N9.Plane.Data.Tests.quiet_gap
#print axioms SPR.N9.Plane.Data.Tests.quiet_gap
#check SPR.N9.Plane.Data.Tests.quiet
#print axioms SPR.N9.Plane.Data.Tests.quiet
#check SPR.N9.Raised.separate
#print axioms SPR.N9.Raised.separate
#check SPR.N9.Raised.Window.clash
#print axioms SPR.N9.Raised.Window.clash
#check SPR.N9.Plane.Data.Up.bound
#print axioms SPR.N9.Plane.Data.Up.bound
#check SPR.N9.Plane.Data.Tests.gain_lt
#print axioms SPR.N9.Plane.Data.Tests.gain_lt
#check SPR.N9.Plane.Data.Up.angle_ends
#print axioms SPR.N9.Plane.Data.Up.angle_ends
#check SPR.N9.Fold.checks
#print axioms SPR.N9.Fold.checks
#check SPR.N9.Plane.Data.Up.impossible
#print axioms SPR.N9.Plane.Data.Up.impossible
#check SPR.N9.Plane.Data.Tests.toll_le
#print axioms SPR.N9.Plane.Data.Tests.toll_le
#check SPR.N9.Plane.Data.Tests.impossible
#print axioms SPR.N9.Plane.Data.Tests.impossible
#check SPR.N9.Middle.exceeds
#print axioms SPR.N9.Middle.exceeds
#check SPR.N9.Middle.count
#print axioms SPR.N9.Middle.count
#check SPR.N9.afterMiddleIff
#print axioms SPR.N9.afterMiddleIff
#check SPR.N9.afterMiddleLimitIff
#print axioms SPR.N9.afterMiddleLimitIff
#check SPR.N9.Residues.Alternates.third_neg
#print axioms SPR.N9.Residues.Alternates.third_neg
#check SPR.N9.Residues.Row.front_test
#print axioms SPR.N9.Residues.Row.front_test
#check SPR.N9.Residues.Row.third_test
#print axioms SPR.N9.Residues.Row.third_test
#check SPR.N9.Residues.Row.low_gap
#print axioms SPR.N9.Residues.Row.low_gap
#check SPR.N9.Residues.Row.steep_core
#print axioms SPR.N9.Residues.Row.steep_core
#check SPR.N9.Residues.Row.gap_x
#print axioms SPR.N9.Residues.Row.gap_x
#check SPR.N9.Residues.Row.steep_x
#print axioms SPR.N9.Residues.Row.steep_x
#check SPR.N9.Residues.Row.pair_sum
#print axioms SPR.N9.Residues.Row.pair_sum
#check SPR.N9.Residues.Row.tail_gap
#print axioms SPR.N9.Residues.Row.tail_gap
#check SPR.N9.Residues.Row.cut_product
#print axioms SPR.N9.Residues.Row.cut_product
#check SPR.N9.Residues.Row.volume
#print axioms SPR.N9.Residues.Row.volume
#check SPR.N9.Residues.Row.amp_limit
#print axioms SPR.N9.Residues.Row.amp_limit
#check SPR.N9.Residues.Row.amp_one
#print axioms SPR.N9.Residues.Row.amp_one
#check SPR.N9.Residues.Row.amp_flip
#print axioms SPR.N9.Residues.Row.amp_flip
#check SPR.N9.Residues.Row.same_box
#print axioms SPR.N9.Residues.Row.same_box
#check SPR.N9.Residues.Row.product_one
#print axioms SPR.N9.Residues.Row.product_one
#check SPR.N9.Plane.Data.Ridge.impossible
#print axioms SPR.N9.Plane.Data.Ridge.impossible
#check SPR.N9.Crest.large_curve
#print axioms SPR.N9.Crest.large_curve
#check SPR.N9.Crest.Source.square
#print axioms SPR.N9.Crest.Source.square
#check SPR.N9.Crest.Source.Tests.positive
#print axioms SPR.N9.Crest.Source.Tests.positive
#check SPR.N9.Crest.Source.Tests.gain
#print axioms SPR.N9.Crest.Source.Tests.gain
#check SPR.N9.Crest.Descent.lower
#print axioms SPR.N9.Crest.Descent.lower
#check SPR.N9.Summit.Scene.half
#print axioms SPR.N9.Summit.Scene.half
#check SPR.N9.Bend.Fan.tail_step
#print axioms SPR.N9.Bend.Fan.tail_step
#check SPR.N9.Bend.Fan.half_physical
#print axioms SPR.N9.Bend.Fan.half_physical
#check SPR.N9.Residues.Row.extract
#print axioms SPR.N9.Residues.Row.extract
#check SPR.N9.Residues.Row.height
#print axioms SPR.N9.Residues.Row.height
#check SPR.N9.Rebate.insured
#print axioms SPR.N9.Rebate.insured
#check SPR.N9.Residues.Row.refund
#print axioms SPR.N9.Residues.Row.refund
#check SPR.N9.Residues.Row.gap_value
#print axioms SPR.N9.Residues.Row.gap_value
#check SPR.N9.Residues.Row.width_bound
#print axioms SPR.N9.Residues.Row.width_bound
#check SPR.N9.Residues.Row.product_eq
#print axioms SPR.N9.Residues.Row.product_eq
#check SPR.N9.Rebate.tilt_shift
#print axioms SPR.N9.Rebate.tilt_shift
#check SPR.N9.Residues.Row.descent
#print axioms SPR.N9.Residues.Row.descent
#check SPR.N9.Bend.Fan.unit_charged
#print axioms SPR.N9.Bend.Fan.unit_charged
#check SPR.N9.Residues.Row.fourth_unit
#print axioms SPR.N9.Residues.Row.fourth_unit
#check SPR.N9.Residues.Row.fourth_charge
#print axioms SPR.N9.Residues.Row.fourth_charge
#check SPR.N9.Residues.Row.b_jet
#print axioms SPR.N9.Residues.Row.b_jet
#check SPR.N9.Residues.Row.b_chart
#print axioms SPR.N9.Residues.Row.b_chart
#check SPR.N9.Residues.Row.strip_p
#print axioms SPR.N9.Residues.Row.strip_p
#check SPR.N9.Residues.Row.second_charge
#print axioms SPR.N9.Residues.Row.second_charge
#check SPR.N9.Residues.Row.point_tests
#print axioms SPR.N9.Residues.Row.point_tests
#check SPR.N9.SixBox.pass
#print axioms SPR.N9.SixBox.pass
#check SPR.N9.SixBox.Fits.survives
#print axioms SPR.N9.SixBox.Fits.survives
#check SPR.N9.SixBox.impossible
#print axioms SPR.N9.SixBox.impossible
#check SPR.N9.SixBox.reject
#print axioms SPR.N9.SixBox.reject
#check SPR.N9.SixBox.count
#print axioms SPR.N9.SixBox.count
#check SPR.N9.afterSixBoxIff
#print axioms SPR.N9.afterSixBoxIff
#check SPR.N9.afterSixBoxLimitIff
#print axioms SPR.N9.afterSixBoxLimitIff
#check SPR.N9.Pole44.Chart.separation
#print axioms SPR.N9.Pole44.Chart.separation
#check SPR.N9.Pole44.Chart.product
#print axioms SPR.N9.Pole44.Chart.product
#check SPR.N9.Pole44.Start.full_rate
#print axioms SPR.N9.Pole44.Start.full_rate
#check SPR.N9.Pole44.Tests.scaled_raw
#print axioms SPR.N9.Pole44.Tests.scaled_raw
#check SPR.N9.Pole44.necessary
#print axioms SPR.N9.Pole44.necessary
#check SPR.N9.Pane.reject
#print axioms SPR.N9.Pane.reject
#check SPR.N9.Pane.refute
#print axioms SPR.N9.Pane.refute
#check SPR.N9.Pane.Cell.cover
#print axioms SPR.N9.Pane.Cell.cover
#check SPR.N9.Pane.count
#print axioms SPR.N9.Pane.count
#check SPR.N9.afterPaneIff
#print axioms SPR.N9.afterPaneIff
#check SPR.N9.afterPaneLimitIff
#print axioms SPR.N9.afterPaneLimitIff
#check SPR.N9.PairCone.Gaps.checked
#print axioms SPR.N9.PairCone.Gaps.checked
#check SPR.N9.PairCone.collect_two
#print axioms SPR.N9.PairCone.collect_two
#check SPR.N9.PairCone.Arm.lane2
#print axioms SPR.N9.PairCone.Arm.lane2
#check SPR.N9.SecPair.Span.obstruct
#print axioms SPR.N9.SecPair.Span.obstruct
#check SPR.N9.SecPair.Span.dd_drop
#print axioms SPR.N9.SecPair.Span.dd_drop
#check SPR.N9.PairJet.Stage.Reads.drop
#print axioms SPR.N9.PairJet.Stage.Reads.drop
#check SPR.N9.PairJet.Stage.step2
#print axioms SPR.N9.PairJet.Stage.step2
#check SPR.N9.PairJet.Stage.two
#print axioms SPR.N9.PairJet.Stage.two
#check SPR.N9.PairJet.Stage.all
#print axioms SPR.N9.PairJet.Stage.all
#check SPR.N9.PairJet.Stage.admissible
#print axioms SPR.N9.PairJet.Stage.admissible
#check SPR.N9.PairWidth.PositiveCoeffs.split
#print axioms SPR.N9.PairWidth.PositiveCoeffs.split
#check SPR.N9.PairWidth.late_bound
#print axioms SPR.N9.PairWidth.late_bound
#check SPR.N9.PairWidth.Readings.price
#print axioms SPR.N9.PairWidth.Readings.price
#check SPR.N9.PairWidth.Package.obtain_test
#print axioms SPR.N9.PairWidth.Package.obtain_test
#check SPR.N9.PairWidth.Package.impossible
#print axioms SPR.N9.PairWidth.Package.impossible
#check SPR.N9.Terminal.Chart.allRoots
#print axioms SPR.N9.Terminal.Chart.allRoots
#check SPR.N9.Terminal.Chart.price
#print axioms SPR.N9.Terminal.Chart.price
#check SPR.N9.Terminal.Chart.impossible
#print axioms SPR.N9.Terminal.Chart.impossible
#check SPR.N9.Terminal.reject
#print axioms SPR.N9.Terminal.reject
#check SPR.N9.Terminal.count
#print axioms SPR.N9.Terminal.count
#check SPR.N9.afterTerminalIff
#print axioms SPR.N9.afterTerminalIff
#check SPR.N9.afterTerminalLimitIff
#print axioms SPR.N9.afterTerminalLimitIff
#check SPR.N9.LongPair.Chart.allRoots
#print axioms SPR.N9.LongPair.Chart.allRoots
#check SPR.N9.LongPair.Chart.price
#print axioms SPR.N9.LongPair.Chart.price
#check SPR.N9.LongPair.Chart.terminal_fee
#print axioms SPR.N9.LongPair.Chart.terminal_fee
#check SPR.N9.LongPair.Chart.impossible
#print axioms SPR.N9.LongPair.Chart.impossible
#check SPR.N9.LongPair.reject
#print axioms SPR.N9.LongPair.reject
#check SPR.N9.LongPair.count
#print axioms SPR.N9.LongPair.count
#check SPR.N9.afterLongPairIff
#print axioms SPR.N9.afterLongPairIff
#check SPR.N9.afterLongPairLimitIff
#print axioms SPR.N9.afterLongPairLimitIff
#check SPR.N9.PeakCone.Peak.gain
#print axioms SPR.N9.PeakCone.Peak.gain
#check SPR.N9.PeakCone.Peak.root_cost
#print axioms SPR.N9.PeakCone.Peak.root_cost
#check SPR.N9.PeakCone.Peak.impossible
#print axioms SPR.N9.PeakCone.Peak.impossible
#check SPR.N9.PeakJet.Factors.main
#print axioms SPR.N9.PeakJet.Factors.main
#check SPR.N9.PeakJet.Model.impossible
#print axioms SPR.N9.PeakJet.Model.impossible
#check SPR.N9.PeakPlace.Place.stationary
#print axioms SPR.N9.PeakPlace.Place.stationary
#check SPR.N9.PeakPlace.harmonic
#print axioms SPR.N9.PeakPlace.harmonic
#check SPR.N9.Coda.Frame.radius
#print axioms SPR.N9.Coda.Frame.radius
#check SPR.N9.Wide.Tail.raw
#print axioms SPR.N9.Wide.Tail.raw
#check SPR.N9.Wide.Tail.test_all
#print axioms SPR.N9.Wide.Tail.test_all
#check SPR.N9.Coda.Frame.tests
#print axioms SPR.N9.Coda.Frame.tests
#check SPR.N9.FullCell.Cell.cover
#print axioms SPR.N9.FullCell.Cell.cover
#check SPR.N9.FullCell.refute
#print axioms SPR.N9.FullCell.refute
#check SPR.N9.Coda.impossible
#print axioms SPR.N9.Coda.impossible
#check SPR.N9.Coda.count
#print axioms SPR.N9.Coda.count
#check SPR.N9.afterCodaIff
#print axioms SPR.N9.afterCodaIff
#check SPR.N9.afterCodaLimitIff
#print axioms SPR.N9.afterCodaLimitIff
#check SPR.N9.Reprice.admissible
#print axioms SPR.N9.Reprice.admissible
#check SPR.N9.Reprice.impossible
#print axioms SPR.N9.Reprice.impossible
#check SPR.N9.Delayed.early_peak
#print axioms SPR.N9.Delayed.early_peak
#check SPR.N9.Delayed.two_poles
#print axioms SPR.N9.Delayed.two_poles
#check SPR.N9.Delayed.Chart.impossible
#print axioms SPR.N9.Delayed.Chart.impossible
#check SPR.N9.Delayed.reject
#print axioms SPR.N9.Delayed.reject
#check SPR.N9.Delayed.count
#print axioms SPR.N9.Delayed.count
#check SPR.N9.afterDelayedIff
#print axioms SPR.N9.afterDelayedIff
#check SPR.N9.afterDelayedLimitIff
#print axioms SPR.N9.afterDelayedLimitIff
#check SPR.N9.Terminal.Frame.gateway_exists
#print axioms SPR.N9.Terminal.Frame.gateway_exists
#check SPR.N9.LongPair.Chart.gateway_exists
#print axioms SPR.N9.LongPair.Chart.gateway_exists
#check SPR.N9.Gateway.reject_all
#print axioms SPR.N9.Gateway.reject_all
#check SPR.N9.Gateway.count
#print axioms SPR.N9.Gateway.count
#check SPR.N9.afterGatewayIff
#print axioms SPR.N9.afterGatewayIff
#check SPR.N9.afterGatewayLimitIff
#print axioms SPR.N9.afterGatewayLimitIff
#check SPR.N9.Single.direct_chart
#print axioms SPR.N9.Single.direct_chart
#check SPR.N9.Single.reciprocal_chart
#print axioms SPR.N9.Single.reciprocal_chart
#check SPR.N9.Single.tests
#print axioms SPR.N9.Single.tests
#check SPR.N9.Single.small
#print axioms SPR.N9.Single.small
#check SPR.N9.Single.Contact.stationary
#print axioms SPR.N9.Single.Contact.stationary
#check SPR.N9.Single.bounds
#print axioms SPR.N9.Single.bounds
#check SPR.N9.RightPair.Data.identity
#print axioms SPR.N9.RightPair.Data.identity
#check SPR.N9.RightPair.forced
#print axioms SPR.N9.RightPair.forced
#check SPR.N9.RightPair.cost
#print axioms SPR.N9.RightPair.cost
#check SPR.N9.RightPair.Price.apply
#print axioms SPR.N9.RightPair.Price.apply
#check SPR.N9.RightPair.Tail.price
#print axioms SPR.N9.RightPair.Tail.price
#check SPR.N9.RightPair.distant
#print axioms SPR.N9.RightPair.distant
#check SPR.N9.RightPair.together
#print axioms SPR.N9.RightPair.together
#check SPR.N9.RightPair.ceiling
#print axioms SPR.N9.RightPair.ceiling
#check SPR.N9.RightPair.Price.product
#print axioms SPR.N9.RightPair.Price.product
#check SPR.N9.RightPair.Odd.down
#print axioms SPR.N9.RightPair.Odd.down
#check SPR.N9.RightPair.Odd.bound
#print axioms SPR.N9.RightPair.Odd.bound
#check SPR.N9.RightPair.Odd.normalize
#print axioms SPR.N9.RightPair.Odd.normalize
#check SPR.N9.TwinFee.ends
#print axioms SPR.N9.TwinFee.ends
#check SPR.N9.TwinFee.paid
#print axioms SPR.N9.TwinFee.paid
#check SPR.N9.TwinFee.first_cap
#print axioms SPR.N9.TwinFee.first_cap
#check SPR.N9.TwinFee.second_cap
#print axioms SPR.N9.TwinFee.second_cap
#check SPR.N9.TwinFee.bills
#print axioms SPR.N9.TwinFee.bills
#check SPR.N9.TwinFee.credit
#print axioms SPR.N9.TwinFee.credit
#check SPR.N9.TwinFee.share
#print axioms SPR.N9.TwinFee.share
#check SPR.N9.TwinFee.mix
#print axioms SPR.N9.TwinFee.mix
#check SPR.N9.RightEven.Frame.clear
#print axioms SPR.N9.RightEven.Frame.clear
#check SPR.N9.RightEven.Frame.paid
#print axioms SPR.N9.RightEven.Frame.paid
#check SPR.N9.RightEven.Frame.Readings.portion
#print axioms SPR.N9.RightEven.Frame.Readings.portion
#check SPR.N9.PairBridge.Desk.OddData.gain_bound
#print axioms SPR.N9.PairBridge.Desk.OddData.gain_bound
#check SPR.N9.PairBridge.Desk.reject
#print axioms SPR.N9.PairBridge.Desk.reject
#check SPR.N9.PairBridge.Desk.area_bound
#print axioms SPR.N9.PairBridge.Desk.area_bound
#check SPR.N9.PairBridge.Desk.short
#print axioms SPR.N9.PairBridge.Desk.short
#check SPR.N9.HighBill.normalized
#print axioms SPR.N9.HighBill.normalized
#check SPR.N9.HighBill.good
#print axioms SPR.N9.HighBill.good
#check SPR.N9.HighBill.Table.capacity
#print axioms SPR.N9.HighBill.Table.capacity
#check SPR.N9.HighBill.Safe.sound
#print axioms SPR.N9.HighBill.Safe.sound
#check SPR.N9.HighBill.Safe.complete
#print axioms SPR.N9.HighBill.Safe.complete
#check SPR.N9.HighBill.Table.movement
#print axioms SPR.N9.HighBill.Table.movement
#check SPR.N9.HighBill.Table.cover
#print axioms SPR.N9.HighBill.Table.cover
#check SPR.N9.Radial.Radius.inside
#print axioms SPR.N9.Radial.Radius.inside
#check SPR.N9.Radial.Radius.outside
#print axioms SPR.N9.Radial.Radius.outside
#check SPR.N9.Radial.First.bound
#print axioms SPR.N9.Radial.First.bound
#check SPR.N9.Radial.tips
#print axioms SPR.N9.Radial.tips
#check SPR.N9.Radial.Lane.fixed
#print axioms SPR.N9.Radial.Lane.fixed
#check SPR.N9.Radial.Moving.bound
#print axioms SPR.N9.Radial.Moving.bound
#check SPR.N9.Radial.Lane.both_tips
#print axioms SPR.N9.Radial.Lane.both_tips
#check SPR.N9.Radial.Lane.moving
#print axioms SPR.N9.Radial.Lane.moving
#check SPR.N9.Extra.fee
#print axioms SPR.N9.Extra.fee
#check SPR.N9.Extra.use_both
#print axioms SPR.N9.Extra.use_both
#check SPR.N9.Extra.reject
#print axioms SPR.N9.Extra.reject
#check SPR.N9.Extra.portion
#print axioms SPR.N9.Extra.portion
#check SPR.N9.SecondBill.Pack.retain
#print axioms SPR.N9.SecondBill.Pack.retain
#check SPR.N9.SecondBill.High.bound
#print axioms SPR.N9.SecondBill.High.bound
#check SPR.N9.SecondBill.Low.bound
#print axioms SPR.N9.SecondBill.Low.bound
#check SPR.N9.SecondBill.Ledger.second
#print axioms SPR.N9.SecondBill.Ledger.second
#check SPR.N9.SecondBill.reject
#print axioms SPR.N9.SecondBill.reject
#check SPR.N9.EndPair.Chart.coupled
#print axioms SPR.N9.EndPair.Chart.coupled
#check SPR.N9.EndPair.Chart.joint
#print axioms SPR.N9.EndPair.Chart.joint
#check SPR.N9.EndPair.Chart.allRoots
#print axioms SPR.N9.EndPair.Chart.allRoots
#check SPR.N9.EndPair.Chart.beyond
#print axioms SPR.N9.EndPair.Chart.beyond
#check SPR.N9.EndPair.Chart.remote
#print axioms SPR.N9.EndPair.Chart.remote
#check SPR.N9.EndPair.Chart.price
#print axioms SPR.N9.EndPair.Chart.price
#check SPR.N9.EndPair.Chart.allowance
#print axioms SPR.N9.EndPair.Chart.allowance
#check SPR.N9.EndPair.Chart.spaced
#print axioms SPR.N9.EndPair.Chart.spaced
#check SPR.N9.EndPair.Chart.identity
#print axioms SPR.N9.EndPair.Chart.identity
#check SPR.N9.EndPair.Chart.impossible
#print axioms SPR.N9.EndPair.Chart.impossible
#check SPR.N9.EndPair.reject
#print axioms SPR.N9.EndPair.reject
#check SPR.N9.EndPair.count
#print axioms SPR.N9.EndPair.count
#check SPR.N9.afterEndPairLimitIff
#print axioms SPR.N9.afterEndPairLimitIff
#check SPR.N9.EndPair.Inventory.physical
#print axioms SPR.N9.EndPair.Inventory.physical
#check SPR.N9.EndPair.Inventory.witnesses
#print axioms SPR.N9.EndPair.Inventory.witnesses
#check SPR.N9.synthesisIffNoRemainingWitness
#print axioms SPR.N9.synthesisIffNoRemainingWitness
#check SPR.N9.Relocate.direct_chart
#print axioms SPR.N9.Relocate.direct_chart
#check SPR.N9.Relocate.reciprocal_chart
#print axioms SPR.N9.Relocate.reciprocal_chart
#check SPR.N9.Relocate.Layout.coincident
#print axioms SPR.N9.Relocate.Layout.coincident
#check SPR.N9.Relocate.Layout.distance
#print axioms SPR.N9.Relocate.Layout.distance
#check SPR.N9.Relocate.Layout.short
#print axioms SPR.N9.Relocate.Layout.short
#check SPR.N9.Relocate.Layout.half
#print axioms SPR.N9.Relocate.Layout.half
#check SPR.N9.Quartet.ofSource
#print axioms SPR.N9.Quartet.ofSource
#check SPR.N9.Quartet.Shape.boost_paid
#print axioms SPR.N9.Quartet.Shape.boost_paid
#check SPR.N9.Quartet.Strip.strict
#print axioms SPR.N9.Quartet.Strip.strict
#check SPR.N9.Quartet.Strip.inside
#print axioms SPR.N9.Quartet.Strip.inside
#check SPR.N9.Quartet.direct_band
#print axioms SPR.N9.Quartet.direct_band
#check SPR.N9.Quartet.reverse_band
#print axioms SPR.N9.Quartet.reverse_band
#check SPR.N9.Relocate.Layout.barrier
#print axioms SPR.N9.Relocate.Layout.barrier
#check SPR.N9.Relocate.Layout.physical
#print axioms SPR.N9.Relocate.Layout.physical
#check SPR.N9.TwoPrices.spacing
#print axioms SPR.N9.TwoPrices.spacing
#check SPR.N9.TwoPrices.physical
#print axioms SPR.N9.TwoPrices.physical
#check SPR.N9.TwoPrices.coarse
#print axioms SPR.N9.TwoPrices.coarse
#check SPR.N9.TwoPrices.concentrated
#print axioms SPR.N9.TwoPrices.concentrated
#check SPR.N9.TwoPrices.Band.allowance
#print axioms SPR.N9.TwoPrices.Band.allowance
#check SPR.N9.TwoPrices.Band.terminal
#print axioms SPR.N9.TwoPrices.Band.terminal
#check SPR.N9.TwoPrices.Band.mark
#print axioms SPR.N9.TwoPrices.Band.mark
#check SPR.N9.TwoPrices.Band.true_end
#print axioms SPR.N9.TwoPrices.Band.true_end
#check SPR.N9.SecantPins.crossing
#print axioms SPR.N9.SecantPins.crossing
#check SPR.N9.SecantPins.sharper
#print axioms SPR.N9.SecantPins.sharper
#check SPR.N9.SecantPins.necessary
#print axioms SPR.N9.SecantPins.necessary
#check SPR.N9.SecantPins.end_eq
#print axioms SPR.N9.SecantPins.end_eq
#check SPR.N9.SecantPins.required
#print axioms SPR.N9.SecantPins.required
#check SPR.N9.SecantPins.early_eq
#print axioms SPR.N9.SecantPins.early_eq
#check SPR.N9.SecantPins.joint
#print axioms SPR.N9.SecantPins.joint
#check SPR.N9.SecantPins.window
#print axioms SPR.N9.SecantPins.window
#check SPR.N9.SecantPins.checks
#print axioms SPR.N9.SecantPins.checks
#check SPR.N9.SecantPins.both
#print axioms SPR.N9.SecantPins.both
#check SPR.N9.SecantPins.at_pin
#print axioms SPR.N9.SecantPins.at_pin
#check SPR.N9.SecantPins.improved
#print axioms SPR.N9.SecantPins.improved
#check SPR.N9.SecantPins.between
#print axioms SPR.N9.SecantPins.between
#check SPR.N9.SecantPins.curvature
#print axioms SPR.N9.SecantPins.curvature
#check SPR.N9.SecantPins.third
#print axioms SPR.N9.SecantPins.third
#check SPR.N9.SecantPins.conditions
#print axioms SPR.N9.SecantPins.conditions
#check SPR.N9.SecantPins.both_conditions
#print axioms SPR.N9.SecantPins.both_conditions
#check SPR.N9.SecantPins.paidP
#print axioms SPR.N9.SecantPins.paidP
#check SPR.N9.SecantPins.shared
#print axioms SPR.N9.SecantPins.shared
#check SPR.N9.SecantPins.both_shared
#print axioms SPR.N9.SecantPins.both_shared
#check SPR.N9.SecantPins.moving_upper
#print axioms SPR.N9.SecantPins.moving_upper
#check SPR.N9.SecantPins.cross_eq
#print axioms SPR.N9.SecantPins.cross_eq
#check SPR.N9.SecantPins.opposite
#print axioms SPR.N9.SecantPins.opposite
#check SPR.N9.SecantPins.both_opposite
#print axioms SPR.N9.SecantPins.both_opposite
#check SPR.N9.CommonCubic.physical
#print axioms SPR.N9.CommonCubic.physical
#check SPR.N9.CommonCubic.reconstruct
#print axioms SPR.N9.CommonCubic.reconstruct
#check SPR.N9.CommonCubic.both
#print axioms SPR.N9.CommonCubic.both
#check SPR.N9.Relocate.Layout.shifted_pair
#print axioms SPR.N9.Relocate.Layout.shifted_pair
#check SPR.N9.BothValues.shifted
#print axioms SPR.N9.BothValues.shifted
#check SPR.N9.BothValues.debit
#print axioms SPR.N9.BothValues.debit
#check SPR.N9.BothValues.credit
#print axioms SPR.N9.BothValues.credit
#check SPR.N9.BothValues.keep
#print axioms SPR.N9.BothValues.keep
#check SPR.N9.BothValues.on_chart
#print axioms SPR.N9.BothValues.on_chart
#check SPR.N9.BothValues.paired
#print axioms SPR.N9.BothValues.paired
#check SPR.N9.BothValues.shifted_width
#print axioms SPR.N9.BothValues.shifted_width
#check SPR.N9.FifthBox.pass
#print axioms SPR.N9.FifthBox.pass
#check SPR.N9.FifthBox.Point.impossible
#print axioms SPR.N9.FifthBox.Point.impossible
#check SPR.N9.BothValues.Units.reading
#print axioms SPR.N9.BothValues.Units.reading
#check SPR.N9.BothValues.impossible
#print axioms SPR.N9.BothValues.impossible
#check SPR.N9.BothValues.reject
#print axioms SPR.N9.BothValues.reject
#check SPR.N9.BothValues.Inventory.physical
#print axioms SPR.N9.BothValues.Inventory.physical
#check SPR.N9.BothValues.Inventory.witnesses
#print axioms SPR.N9.BothValues.Inventory.witnesses
#check SPR.N9.BothValues.Inventory.counts
#print axioms SPR.N9.BothValues.Inventory.counts
#check SPR.N9.afterBothValuesIff
#print axioms SPR.N9.afterBothValuesIff
#check SPR.N9.synthesisIffAfterBothValues
#print axioms SPR.N9.synthesisIffAfterBothValues
#check SPR.N9.Hermite66.Window.bound
#print axioms SPR.N9.Hermite66.Window.bound
#check SPR.N9.Chord66.Link.sharp
#print axioms SPR.N9.Chord66.Link.sharp
#check SPR.N9.Chord66.tight
#print axioms SPR.N9.Chord66.tight
#check SPR.N9.Twin66.Marked.upper
#print axioms SPR.N9.Twin66.Marked.upper
#check SPR.N9.Twin66.Marked.fee
#print axioms SPR.N9.Twin66.Marked.fee
#check SPR.N9.Twin66.necessary
#print axioms SPR.N9.Twin66.necessary
#check SPR.N9.Large66.short
#print axioms SPR.N9.Large66.short
#check SPR.N9.Late66.height_small
#print axioms SPR.N9.Late66.height_small
#check SPR.N9.Late66.contact
#print axioms SPR.N9.Late66.contact
#check SPR.N9.Late66.necessary
#print axioms SPR.N9.Late66.necessary
#check SPR.N9.Middle66.necessary
#print axioms SPR.N9.Middle66.necessary
#check SPR.N9.Menu66.positive
#print axioms SPR.N9.Menu66.positive
#check SPR.N9.Power66.position
#print axioms SPR.N9.Power66.position
#check SPR.N9.Cap66.joint
#print axioms SPR.N9.Cap66.joint
#check SPR.N9.Finish66.total_pos
#print axioms SPR.N9.Finish66.total_pos
#check SPR.N9.Finish66.impossible
#print axioms SPR.N9.Finish66.impossible
#check SPR.N9.Finish66.strip
#print axioms SPR.N9.Finish66.strip
#check SPR.N9.Finish66.Inventory.physical
#print axioms SPR.N9.Finish66.Inventory.physical
#check SPR.N9.Finish66.Inventory.witnesses
#print axioms SPR.N9.Finish66.Inventory.witnesses
#check SPR.N9.Finish66.Inventory.counts
#print axioms SPR.N9.Finish66.Inventory.counts
#check SPR.N9.Finish66.criterion
#print axioms SPR.N9.Finish66.criterion
#check SPR.N9.synthesisIffAfterFinish66
#print axioms SPR.N9.synthesisIffAfterFinish66
#check SPR.N9.Across45.direct_layout
#print axioms SPR.N9.Across45.direct_layout
#check SPR.N9.Across45.reciprocal_layout
#print axioms SPR.N9.Across45.reciprocal_layout
#check SPR.N9.Across45.Layout.reach
#print axioms SPR.N9.Across45.Layout.reach
#check SPR.N9.Across45.Layout.endcap
#print axioms SPR.N9.Across45.Layout.endcap
#check SPR.N9.Across45.Layout.window
#print axioms SPR.N9.Across45.Layout.window
#check SPR.N9.Across45.Layout.ceiling
#print axioms SPR.N9.Across45.Layout.ceiling
#check SPR.N9.FreePin.Layout.extract
#print axioms SPR.N9.FreePin.Layout.extract
#check SPR.N9.FreePin.Layout.Tests.persist
#print axioms SPR.N9.FreePin.Layout.Tests.persist
#check SPR.N9.FreePin.Layout.one_way
#print axioms SPR.N9.FreePin.Layout.one_way
#check SPR.N9.FreePin.Layout.physical
#print axioms SPR.N9.FreePin.Layout.physical
#check SPR.N9.FreePin.Layout.slope
#print axioms SPR.N9.FreePin.Layout.slope
#check SPR.N9.FreePin.Layout.threshold
#print axioms SPR.N9.FreePin.Layout.threshold
#check SPR.N9.FreePin.Layout.obstruction
#print axioms SPR.N9.FreePin.Layout.obstruction
#check SPR.N9.FreePin.Layout.obtain_tail
#print axioms SPR.N9.FreePin.Layout.obtain_tail
#check SPR.N9.FreePin.Layout.Tail.price
#print axioms SPR.N9.FreePin.Layout.Tail.price
#check SPR.N9.FreePin.Layout.reserve
#print axioms SPR.N9.FreePin.Layout.reserve
#check SPR.N9.FreePin.Layout.concentrated
#print axioms SPR.N9.FreePin.Layout.concentrated
#check SPR.N9.FreePin.Layout.defect_all
#print axioms SPR.N9.FreePin.Layout.defect_all
#check SPR.N9.FreePin.Layout.strict_minor
#print axioms SPR.N9.FreePin.Layout.strict_minor
#check SPR.N9.Across45.Layout.simultaneous
#print axioms SPR.N9.Across45.Layout.simultaneous
#check SPR.N9.Across45.Layout.fee_cap
#print axioms SPR.N9.Across45.Layout.fee_cap
#check SPR.N9.Across45.Layout.normalized
#print axioms SPR.N9.Across45.Layout.normalized
#check SPR.N9.Across45.Layout.discriminant
#print axioms SPR.N9.Across45.Layout.discriminant
#check SPR.N9.Across45.Layout.eight
#print axioms SPR.N9.Across45.Layout.eight
#check SPR.N9.Splice.rare
#print axioms SPR.N9.Splice.rare
#check SPR.N9.Trim.criterion
#print axioms SPR.N9.Trim.criterion
#check SPR.N9.Crossing.ceiling
#print axioms SPR.N9.Crossing.ceiling
#check SPR.N9.Crossing.reject
#print axioms SPR.N9.Crossing.reject
#check SPR.N9.Crossing.Inventory.witnesses
#print axioms SPR.N9.Crossing.Inventory.witnesses
#check SPR.N9.synthesisIffAfterCrossing
#print axioms SPR.N9.synthesisIffAfterCrossing
#check SPR.N9.Coupled.reserve
#print axioms SPR.N9.Coupled.reserve
#check SPR.N9.Coupled.choose_move
#print axioms SPR.N9.Coupled.choose_move
#check SPR.N9.Coupled.reject
#print axioms SPR.N9.Coupled.reject
#check SPR.N9.Coupled.Inventory.witnesses
#print axioms SPR.N9.Coupled.Inventory.witnesses
#check SPR.N9.synthesisIffAfterCoupled
#print axioms SPR.N9.synthesisIffAfterCoupled
#check SPR.N9.TwinSlide.credit
#print axioms SPR.N9.TwinSlide.credit
#check SPR.N9.TwinSlide.first_gain
#print axioms SPR.N9.TwinSlide.first_gain
#check SPR.N9.TwinSlide.either_price
#print axioms SPR.N9.TwinSlide.either_price
#check SPR.N9.EndPair.Chart.remote
#print axioms SPR.N9.EndPair.Chart.remote
#check SPR.N9.TwinSlide.reject
#print axioms SPR.N9.TwinSlide.reject
#check SPR.N9.TwinSlide.Inventory.witnesses
#print axioms SPR.N9.TwinSlide.Inventory.witnesses
#check SPR.N9.synthesisIffAfterTwinSlide
#print axioms SPR.N9.synthesisIffAfterTwinSlide
#check SPR.N9.LastSeven.Face.start_rate
#print axioms SPR.N9.LastSeven.Face.start_rate
#check SPR.N9.LastSeven.Face.strict_error
#print axioms SPR.N9.LastSeven.Face.strict_error
#check SPR.N9.Bow.rising
#print axioms SPR.N9.Bow.rising
#check SPR.N9.LastSeven.Face.initial_rate
#print axioms SPR.N9.LastSeven.Face.initial_rate
#check SPR.N9.LastSeven.Face.short
#print axioms SPR.N9.LastSeven.Face.short
#check SPR.N9.LastSeven.Face.increase
#print axioms SPR.N9.LastSeven.Face.increase
#check SPR.N9.LastSeven.Face.credit_full
#print axioms SPR.N9.LastSeven.Face.credit_full
#check SPR.N9.LastSeven.Face.cap
#print axioms SPR.N9.LastSeven.Face.cap
#check SPR.N9.LastSeven.Face.loss_bound
#print axioms SPR.N9.LastSeven.Face.loss_bound
#check SPR.N9.LastSeven.Face.paired
#print axioms SPR.N9.LastSeven.Face.paired
#check SPR.N9.LastSeven.Face.displacement
#print axioms SPR.N9.LastSeven.Face.displacement
#check SPR.N9.LastSeven.Face.upper_funds
#print axioms SPR.N9.LastSeven.Face.upper_funds
#check SPR.N9.LastSeven.Face.sixth_slope
#print axioms SPR.N9.LastSeven.Face.sixth_slope
#check SPR.N9.LastSeven.Scalar.bound
#print axioms SPR.N9.LastSeven.Scalar.bound
#check SPR.N9.LastSeven.Face.end_price
#print axioms SPR.N9.LastSeven.Face.end_price
#check SPR.N9.LastSeven.Face.slope_price
#print axioms SPR.N9.LastSeven.Face.slope_price
#check SPR.N9.LastSeven.Face.low_gain
#print axioms SPR.N9.LastSeven.Face.low_gain
#check SPR.N9.LastSeven.Face.back_y
#print axioms SPR.N9.LastSeven.Face.back_y
#check SPR.N9.LastSeven.Face.back_w
#print axioms SPR.N9.LastSeven.Face.back_w
#check SPR.N9.LastSeven.Face.odd_project
#print axioms SPR.N9.LastSeven.Face.odd_project
#check SPR.N9.LastSeven.Face.pr_even
#print axioms SPR.N9.LastSeven.Face.pr_even
#check SPR.N9.LastSeven.Face.min_height
#print axioms SPR.N9.LastSeven.Face.min_height
#check SPR.N9.LastSeven.Face.bulk_first
#print axioms SPR.N9.LastSeven.Face.bulk_first
#check SPR.N9.LastSeven.Face.bulk_second
#print axioms SPR.N9.LastSeven.Face.bulk_second
#check SPR.N9.LastSeven.Face.score_one
#print axioms SPR.N9.LastSeven.Face.score_one
#check SPR.N9.LastSeven.Face.score_two
#print axioms SPR.N9.LastSeven.Face.score_two
#check SPR.N9.LastSeven.Face.panel
#print axioms SPR.N9.LastSeven.Face.panel
#check SPR.N9.LastSeven.Panel.height_A
#print axioms SPR.N9.LastSeven.Panel.height_A
#check SPR.N9.LastSeven.Panel.square_norm
#print axioms SPR.N9.LastSeven.Panel.square_norm
#check SPR.N9.LastSeven.Panel.gain_norm
#print axioms SPR.N9.LastSeven.Panel.gain_norm
#check SPR.N9.LastSeven.Panel.gain_last
#print axioms SPR.N9.LastSeven.Panel.gain_last
#check SPR.N9.Test667.complete
#print axioms SPR.N9.Test667.complete
#check SPR.N9.Test667.Fits.live
#print axioms SPR.N9.Test667.Fits.live
#check SPR.N9.LastSeven.impossible
#print axioms SPR.N9.LastSeven.impossible
#check SPR.N9.LastSeven.reject
#print axioms SPR.N9.LastSeven.reject
#check SPR.N9.LastSeven.Inventory.witnesses
#print axioms SPR.N9.LastSeven.Inventory.witnesses
#check SPR.N9.synthesisIffAfterLastSeven
#print axioms SPR.N9.synthesisIffAfterLastSeven
#check SPR.N9.Pole44.Chart.strong_harmonic
#print axioms SPR.N9.Pole44.Chart.strong_harmonic
#check SPR.N9.Pole44.Chart.late_budget
#print axioms SPR.N9.Pole44.Chart.late_budget
#check SPR.N9.Pole44.Chart.distance_bound
#print axioms SPR.N9.Pole44.Chart.distance_bound
#check SPR.N9.Pole44.Chart.joint_of_realization
#print axioms SPR.N9.Pole44.Chart.joint_of_realization
#check SPR.N9.Twelve.Frame.Live.centre
#print axioms SPR.N9.Twelve.Frame.Live.centre
#check SPR.N9.Twelve.Frame.Live.square
#print axioms SPR.N9.Twelve.Frame.Live.square
#check SPR.N9.Pole44.Chart.real_live
#print axioms SPR.N9.Pole44.Chart.real_live
#check SPR.N9.Pole44.Chart.match_head
#print axioms SPR.N9.Pole44.Chart.match_head
#check SPR.N9.Pole44.Chart.sharp
#print axioms SPR.N9.Pole44.Chart.sharp
#check SPR.N9.Pole44.Chart.five_eighths
#print axioms SPR.N9.Pole44.Chart.five_eighths
#check SPR.N9.Pole44.Chart.two_quadratics
#print axioms SPR.N9.Pole44.Chart.two_quadratics
#check SPR.N9.Chord12.blend
#print axioms SPR.N9.Chord12.blend
#check SPR.N9.Chord12.center
#print axioms SPR.N9.Chord12.center
#check SPR.N9.Twelve.Frame.Live.strong_centre
#print axioms SPR.N9.Twelve.Frame.Live.strong_centre
#check SPR.N9.Pole44.Chart.shifted_bound
#print axioms SPR.N9.Pole44.Chart.shifted_bound
#check SPR.N9.Pole44.Chart.fixed_charge
#print axioms SPR.N9.Pole44.Chart.fixed_charge
#check SPR.N9.FreePin.Layout.Tail.compare
#print axioms SPR.N9.FreePin.Layout.Tail.compare
#check SPR.N9.Twelve.Frame.Live.linear_trace
#print axioms SPR.N9.Twelve.Frame.Live.linear_trace
#check SPR.N9.FreePin.Layout.window_of_realization
#print axioms SPR.N9.FreePin.Layout.window_of_realization
#check SPR.N9.FreePin.Layout.late_equal
#print axioms SPR.N9.FreePin.Layout.late_equal
#check SPR.N9.FreePin.Layout.late_lower
#print axioms SPR.N9.FreePin.Layout.late_lower
#check SPR.N9.FreePin.Layout.gap_of_realization
#print axioms SPR.N9.FreePin.Layout.gap_of_realization
#check SPR.N9.Quartic115.stronger
#print axioms SPR.N9.Quartic115.stronger
#check SPR.N9.FreePin.Layout.prices
#print axioms SPR.N9.FreePin.Layout.prices
#check SPR.N9.Twelve.Frame.first_budget
#print axioms SPR.N9.Twelve.Frame.first_budget
#check SPR.N9.FreePin.Layout.front_and_back
#print axioms SPR.N9.FreePin.Layout.front_and_back
#check SPR.N9.Twelve.Frame.Live.sum_lt
#print axioms SPR.N9.Twelve.Frame.Live.sum_lt
#check SPR.N9.FreePin.Layout.total_price
#print axioms SPR.N9.FreePin.Layout.total_price
#check SPR.N9.Twelve.Frame.Live.root_cap
#print axioms SPR.N9.Twelve.Frame.Live.root_cap
#check SPR.N9.Angle115.single
#print axioms SPR.N9.Angle115.single
#check SPR.N9.Angle115.free
#print axioms SPR.N9.Angle115.free
#check SPR.N9.FreePin.Layout.root_levy
#print axioms SPR.N9.FreePin.Layout.root_levy
#check SPR.N9.Pole44.Chart.test_of_six
#print axioms SPR.N9.Pole44.Chart.test_of_six
#check SPR.N9.Width115.Axis.account_all
#print axioms SPR.N9.Width115.Axis.account_all
#check SPR.N9.Shift.Data.Valid.width_surplus
#print axioms SPR.N9.Shift.Data.Valid.width_surplus
#check SPR.N9.Twelve.Frame.Live.pay_first
#print axioms SPR.N9.Twelve.Frame.Live.pay_first
#check SPR.N9.FreePin.Layout.free_origins
#print axioms SPR.N9.FreePin.Layout.free_origins
#check SPR.N9.Pole44.Chart.both_pay
#print axioms SPR.N9.Pole44.Chart.both_pay
#check SPR.N9.Twelve.Frame.Fifth.interpolate
#print axioms SPR.N9.Twelve.Frame.Fifth.interpolate
#check SPR.N9.Twelve.Frame.Fifth.needed
#print axioms SPR.N9.Twelve.Frame.Fifth.needed
#check SPR.N9.Fifth115.single
#print axioms SPR.N9.Fifth115.single
#check SPR.N9.Fifth115.free
#print axioms SPR.N9.Fifth115.free
#check SPR.N9.Recover115.criterion
#print axioms SPR.N9.Recover115.criterion
#check SPR.N9.Recover115.free
#print axioms SPR.N9.Recover115.free
#check SPR.N9.Width115.Axis.space_identity
#print axioms SPR.N9.Width115.Axis.space_identity
#check SPR.N9.Width115.Axis.product_identity
#print axioms SPR.N9.Width115.Axis.product_identity
#check SPR.N9.Width115.Axis.upper_identity
#print axioms SPR.N9.Width115.Axis.upper_identity
#check SPR.N9.Room115.single
#print axioms SPR.N9.Room115.single
#check SPR.N9.Room115.free
#print axioms SPR.N9.Room115.free
#check SPR.N9.Ratio115.sharp
#print axioms SPR.N9.Ratio115.sharp
#check SPR.N9.Ratio115.single
#print axioms SPR.N9.Ratio115.single
#check SPR.N9.Ratio115.free
#print axioms SPR.N9.Ratio115.free
#check SPR.N9.Pole44.Chart.short_test
#print axioms SPR.N9.Pole44.Chart.short_test
#check SPR.N9.FinalFive.forced
#print axioms SPR.N9.FinalFive.forced
#check SPR.N9.FinalFive.trichotomy
#print axioms SPR.N9.FinalFive.trichotomy
#check SPR.N9.FinalFive.necessary
#print axioms SPR.N9.FinalFive.necessary
#check SPR.N9.synthesisIffThreeFamilies
#print axioms SPR.N9.synthesisIffThreeFamilies
#check SPR.N9.Pole44.Chart.initial_test
#print axioms SPR.N9.Pole44.Chart.initial_test
#check SPR.N9.FreePin.Layout.initial_test
#print axioms SPR.N9.FreePin.Layout.initial_test
#check SPR.N9.FinalFive.early_cases
#print axioms SPR.N9.FinalFive.early_cases
#check SPR.N9.CubicCut.iff_pass
#print axioms SPR.N9.CubicCut.iff_pass
#check SPR.N9.CubicCut.criterion
#print axioms SPR.N9.CubicCut.criterion
#check SPR.N9.Twelve.Frame.Fifth.outer_iff
#print axioms SPR.N9.Twelve.Frame.Fifth.outer_iff
#check SPR.N9.FinalFive.finite_cases
#print axioms SPR.N9.FinalFive.finite_cases
#check SPR.N9.FinalFive.keep
#print axioms SPR.N9.FinalFive.keep
#check SPR.N9.FinalFive.keep_free
#print axioms SPR.N9.FinalFive.keep_free
#check SPR.N9.FinalFive.actual_cases
#print axioms SPR.N9.FinalFive.actual_cases
#check SPR.N9.SixValues.original
#print axioms SPR.N9.SixValues.original
#check SPR.N9.SixValues.Core.Reads.strict
#print axioms SPR.N9.SixValues.Core.Reads.strict
#check SPR.N9.SixValues.Rows.tests
#print axioms SPR.N9.SixValues.Rows.tests
#check SPR.N9.FinalFive.marked_cases
#print axioms SPR.N9.FinalFive.marked_cases
#check SPR.N9.FourValues.direction
#print axioms SPR.N9.FourValues.direction
#check SPR.N9.FourValues.Site.five
#print axioms SPR.N9.FourValues.Site.five
#check SPR.N9.FourValues.Site.restore_high
#print axioms SPR.N9.FourValues.Site.restore_high
#check SPR.N9.FourValues.Site.restore
#print axioms SPR.N9.FourValues.Site.restore
#check SPR.N9.FourValues.Jet.unique
#print axioms SPR.N9.FourValues.Jet.unique
#check SPR.N9.SixValues.Rows.coefficients
#print axioms SPR.N9.SixValues.Rows.coefficients
#check SPR.N9.SixValues.Rows.compatible
#print axioms SPR.N9.SixValues.Rows.compatible
#check SPR.N9.SixValues.Rows.slice_test
#print axioms SPR.N9.SixValues.Rows.slice_test
#check SPR.N9.TripleLine.Basis.unique
#print axioms SPR.N9.TripleLine.Basis.unique
#check SPR.N9.TripleLine.Column.spectrum
#print axioms SPR.N9.TripleLine.Column.spectrum
#check SPR.N9.SixValues.Rows.tangent
#print axioms SPR.N9.SixValues.Rows.tangent
#check SPR.N9.Adjacent.width
#print axioms SPR.N9.Adjacent.width
#check SPR.N9.SixValues.Rows.transfers
#print axioms SPR.N9.SixValues.Rows.transfers
#check SPR.N9.PinCone.four_steps
#print axioms SPR.N9.PinCone.four_steps
#check SPR.N9.PinCone.early
#print axioms SPR.N9.PinCone.early
#check SPR.N9.PinCone.Rising.side
#print axioms SPR.N9.PinCone.Rising.side
#check SPR.N9.FreePin.Layout.crossing
#print axioms SPR.N9.FreePin.Layout.crossing
#check SPR.N9.FreePin.Layout.Crossing.envelope
#print axioms SPR.N9.FreePin.Layout.Crossing.envelope
#check SPR.N9.FreePin.Layout.Envelope.bound
#print axioms SPR.N9.FreePin.Layout.Envelope.bound
#check SPR.N9.FreePin.Layout.paired_prices
#print axioms SPR.N9.FreePin.Layout.paired_prices
#check SPR.N9.TerminalGap.both
#print axioms SPR.N9.TerminalGap.both
#check SPR.N9.TerminalGap.Roots.room
#print axioms SPR.N9.TerminalGap.Roots.room
#check SPR.N9.TerminalGap.Roots.spread
#print axioms SPR.N9.TerminalGap.Roots.spread
#check SPR.N9.FreePin.Layout.separation
#print axioms SPR.N9.FreePin.Layout.separation
#check SPR.N9.FreePin.Layout.Tail.prices
#print axioms SPR.N9.FreePin.Layout.Tail.prices
#check SPR.N9.TerminalGap.Roots.fine
#print axioms SPR.N9.TerminalGap.Roots.fine
#check SPR.N9.FreePin.Layout.Tail.last_test
#print axioms SPR.N9.FreePin.Layout.Tail.last_test
#check SPR.N9.PinCone.upper
#print axioms SPR.N9.PinCone.upper
#check SPR.N9.PinCone.collect
#print axioms SPR.N9.PinCone.collect
#check SPR.N9.FreePin.Layout.Tail.trial_price
#print axioms SPR.N9.FreePin.Layout.Tail.trial_price
#check SPR.N9.FreePin.Layout.Tail.six
#print axioms SPR.N9.FreePin.Layout.Tail.six
#check SPR.N9.FreePin.Layout.Tail.decline
#print axioms SPR.N9.FreePin.Layout.Tail.decline
#check SPR.N9.FreePin.Layout.avoid_tangent
#print axioms SPR.N9.FreePin.Layout.avoid_tangent
#check SPR.N9.PolarGap.both
#print axioms SPR.N9.PolarGap.both
#check SPR.N9.FreePin.Layout.polar_gaps
#print axioms SPR.N9.FreePin.Layout.polar_gaps
#check SPR.N9.FreePin.Layout.fraction_test
#print axioms SPR.N9.FreePin.Layout.fraction_test
#check SPR.N9.FreePin.Layout.Tail.final_cost
#print axioms SPR.N9.FreePin.Layout.Tail.final_cost
#check SPR.N9.FreePin.Layout.Tail.falling_cost
#print axioms SPR.N9.FreePin.Layout.Tail.falling_cost
#check SPR.N9.Pole44.Chart.joint_cost
#print axioms SPR.N9.Pole44.Chart.joint_cost
#check SPR.N9.Pole44.Chart.late_legs
#print axioms SPR.N9.Pole44.Chart.late_legs
#check SPR.N9.Pole44.Chart.positive_line
#print axioms SPR.N9.Pole44.Chart.positive_line
#check SPR.N9.LinePrice.Data.price
#print axioms SPR.N9.LinePrice.Data.price
#check SPR.N9.Pole44.Chart.two_prices
#print axioms SPR.N9.Pole44.Chart.two_prices
#check SPR.N9.SixValues.Rows.final_width
#print axioms SPR.N9.SixValues.Rows.final_width
#check SPR.N9.Pole44.Chart.fifth_tail
#print axioms SPR.N9.Pole44.Chart.fifth_tail
#check SPR.N9.FreePin.Layout.fifth_tail
#print axioms SPR.N9.FreePin.Layout.fifth_tail
#check SPR.N9.Twelve.Frame.Live.left_half
#print axioms SPR.N9.Twelve.Frame.Live.left_half
#check SPR.N9.Twelve.Frame.Live.right_half
#print axioms SPR.N9.Twelve.Frame.Live.right_half
#check SPR.N9.Twelve.Frame.two_power
#print axioms SPR.N9.Twelve.Frame.two_power
#check SPR.N9.Twelve.Frame.Live.early_test
#print axioms SPR.N9.Twelve.Frame.Live.early_test
#check SPR.N9.Pole44.Chart.early_prices
#print axioms SPR.N9.Pole44.Chart.early_prices
#check SPR.N9.FreePin.Layout.early_prices
#print axioms SPR.N9.FreePin.Layout.early_prices
#check SPR.N9.SlopeDrop.ladder
#print axioms SPR.N9.SlopeDrop.ladder
#check SPR.N9.Twelve.Frame.Live.observed
#print axioms SPR.N9.Twelve.Frame.Live.observed
#check SPR.N9.Pole44.Chart.early_rates
#print axioms SPR.N9.Pole44.Chart.early_rates
#check SPR.N9.FreePin.Layout.early_rates
#print axioms SPR.N9.FreePin.Layout.early_rates
#check SPR.N9.FifthSpan.span
#print axioms SPR.N9.FifthSpan.span
#check SPR.N9.Twelve.Frame.Matches.advance
#print axioms SPR.N9.Twelve.Frame.Matches.advance
#check SPR.N9.Pole44.Chart.span_bound
#print axioms SPR.N9.Pole44.Chart.span_bound
#check SPR.N9.Pole44.Chart.three_bounds
#print axioms SPR.N9.Pole44.Chart.three_bounds
#check SPR.N9.Pole44.Chart.fifth_range
#print axioms SPR.N9.Pole44.Chart.fifth_range
#check SPR.N9.FreePin.Layout.fifth_range
#print axioms SPR.N9.FreePin.Layout.fifth_range
#check SPR.N9.Pole44.Chart.early_three
#print axioms SPR.N9.Pole44.Chart.early_three
#check SPR.N9.SlopeDrop.Group.compress
#print axioms SPR.N9.SlopeDrop.Group.compress
#check SPR.N9.SlopeDrop.complement_ladder
#print axioms SPR.N9.SlopeDrop.complement_ladder
#check SPR.N9.Twelve.Frame.Live.complement
#print axioms SPR.N9.Twelve.Frame.Live.complement
#check SPR.N9.SlopeDrop.dominates
#print axioms SPR.N9.SlopeDrop.dominates
#check SPR.N9.Twelve.Frame.Live.bound_pole
#print axioms SPR.N9.Twelve.Frame.Live.bound_pole
#check SPR.N9.Pole44.Chart.pole_range
#print axioms SPR.N9.Pole44.Chart.pole_range
#check SPR.N9.FreePin.Layout.pole_range
#print axioms SPR.N9.FreePin.Layout.pole_range
#check SPR.N9.Twelve.Frame.Fifth.retain
#print axioms SPR.N9.Twelve.Frame.Fifth.retain
#check SPR.N9.ThirdCost.cutoff
#print axioms SPR.N9.ThirdCost.cutoff
#check SPR.N9.FreePin.Layout.retained
#print axioms SPR.N9.FreePin.Layout.retained
#check SPR.N9.Pole44.Chart.early_cut
#print axioms SPR.N9.Pole44.Chart.early_cut
#check SPR.N9.Pole44.Chart.read_mean
#print axioms SPR.N9.Pole44.Chart.read_mean
#check SPR.N9.Pole44.Chart.fee_gap
#print axioms SPR.N9.Pole44.Chart.fee_gap
#check SPR.N9.Pole44.Chart.four_cost
#print axioms SPR.N9.Pole44.Chart.four_cost
#check SPR.N9.PairCap.coupled
#print axioms SPR.N9.PairCap.coupled
#check SPR.N9.FreePin.Layout.pair_test
#print axioms SPR.N9.FreePin.Layout.pair_test
#check SPR.N9.Pole44.Chart.pair_test
#print axioms SPR.N9.Pole44.Chart.pair_test
#check SPR.N9.Width115.Axis.fixed_mean
#print axioms SPR.N9.Width115.Axis.fixed_mean
#check SPR.N9.Pole44.Chart.mean_floor
#print axioms SPR.N9.Pole44.Chart.mean_floor
#check SPR.N9.Pole44.Chart.paired_flow
#print axioms SPR.N9.Pole44.Chart.paired_flow
#check SPR.N9.Pole44.Chart.harmonic_gap
#print axioms SPR.N9.Pole44.Chart.harmonic_gap
#check SPR.N9.Pole44.Chart.gap_demand
#print axioms SPR.N9.Pole44.Chart.gap_demand
#check SPR.N9.FreePin.Layout.sixth_paid
#print axioms SPR.N9.FreePin.Layout.sixth_paid
#check SPR.N9.Pole44.Chart.sixth_paid
#print axioms SPR.N9.Pole44.Chart.sixth_paid
#check SPR.N9.FreePin.Layout.odd_link
#print axioms SPR.N9.FreePin.Layout.odd_link
#check SPR.N9.Pole44.Chart.odd_link
#print axioms SPR.N9.Pole44.Chart.odd_link
#check SPR.N9.Pole44.Chart.fourth_fifth
#print axioms SPR.N9.Pole44.Chart.fourth_fifth
#check SPR.N9.Pole44.Chart.norm_limit
#print axioms SPR.N9.Pole44.Chart.norm_limit
#check SPR.N9.Pole44.Chart.pole_limit
#print axioms SPR.N9.Pole44.Chart.pole_limit
#check SPR.N9.Twelve.Frame.jet_balance
#print axioms SPR.N9.Twelve.Frame.jet_balance
#check SPR.N9.Twelve.Frame.Live.double_charge
#print axioms SPR.N9.Twelve.Frame.Live.double_charge
#check SPR.N9.Ratio115.Short.four
#print axioms SPR.N9.Ratio115.Short.four
#check SPR.N9.Ratio115.Tail.four
#print axioms SPR.N9.Ratio115.Tail.four
#check SPR.N9.Twelve.Frame.Live.pole_cost
#print axioms SPR.N9.Twelve.Frame.Live.pole_cost
#check SPR.N9.Pole44.Chart.fourth_bill
#print axioms SPR.N9.Pole44.Chart.fourth_bill
#check SPR.N9.FreePin.Layout.Tail.pole_bill
#print axioms SPR.N9.FreePin.Layout.Tail.pole_bill
#check SPR.N9.Pole44.Chart.fourth_station
#print axioms SPR.N9.Pole44.Chart.fourth_station
#check SPR.N9.Pole44.Chart.two_limits
#print axioms SPR.N9.Pole44.Chart.two_limits
#check SPR.N9.Pole44.Chart.inside_two
#print axioms SPR.N9.Pole44.Chart.inside_two
#check SPR.N9.Pole44.Chart.two_tangents
#print axioms SPR.N9.Pole44.Chart.two_tangents
#check SPR.N9.FreePin.Layout.quartic_cut
#check SPR.N9.FreePin.Layout.two_exteriors
#check SPR.N9.CrossedPrice.hermite
#check SPR.N9.CrossedPrice.merge
#check SPR.N9.CrossedPrice.compare
#check SPR.N9.FreePin.Layout.crossed_test
#check SPR.N9.CrossedMean.estimate
#check SPR.N9.FreePin.Layout.affine_price
#check SPR.N9.FreePin.Layout.affine_price_at
#check SPR.N9.FreePin.Layout.shift_test
#check SPR.N9.BodyTangent.margin
#check SPR.N9.BodyTangent.Frame.negative
#check SPR.N9.FreePin.Layout.negative_body
#check SPR.N9.FreePin.Layout.gap_escape
#check SPR.N9.FreePin.Layout.gap_either
#check SPR.N9.FreePin.Layout.lower_drop
#check SPR.N9.Terminal.Frame.late_products
#check SPR.N9.ArcPair.both
#check SPR.N9.ArcPair.contact
#check SPR.N9.FreePin.Layout.arc_lt
#check SPR.N9.FreePin.Layout.Tail.arc_slope
#check SPR.N9.Pole44.Chart.slope_reduced
#check SPR.N9.FreePin.Layout.slope_reduced
#check SPR.N9.Twelve.Frame.Fifth.slope_bound
#check SPR.N9.FreePin.Layout.Tail.root_floor
#check SPR.N9.FreePin.Layout.Tail.weighted_window
#check SPR.N9.ArcPair.Readings.strict
#check SPR.N9.FreePin.Layout.pair_threshold
#check SPR.N9.FreePin.Layout.full_gain
#check SPR.N9.FreePin.Layout.price_without_lower
#check SPR.N9.FreePin.Layout.projected_bill
#check SPR.N9.FreePin.Layout.lower_room
#check SPR.N9.FreePin.Layout.short_last
#check SPR.N9.FreePin.Layout.weak_bounds
#check SPR.N9.FreePin.Layout.weak_span
#check SPR.N9.FreePin.Layout.weak_bill
#check SPR.N9.FreePin.Layout.weak_turn
#check SPR.N9.FreePin.Layout.observed_turn
#check SPR.N9.FreePin.Layout.origin_turn
#check SPR.N9.FreePin.Layout.odd_reading
#check SPR.N9.FreePin.Layout.late_odd
#check SPR.N9.FreePin.Layout.early_weak
#check SPR.N9.FreePin.Layout.inside_floor
#check SPR.N9.FreePin.Layout.kept_turn
#check SPR.N9.SixthLine.reduction
#check SPR.N9.FreePin.Layout.Tail.sixth_height
#check SPR.N9.FreePin.Layout.sixth_cost
#check SPR.N9.FreePin.Layout.sixth_late
#check SPR.N9.FreePin.Layout.sixth_cost_at
#check SPR.N9.FreePin.Layout.reject_line
#check SPR.N9.LineDual.eliminate
#check SPR.N9.LineDual.reject
#check SPR.N9.Terminal.Frame.arc_bill
#check SPR.N9.FreePin.Layout.cubic_product
#check SPR.N9.FreePin.Layout.joint_interval
#check SPR.N9.FreePin.Layout.fall_with_pole
#check SPR.N9.FreePin.Layout.last_turn
#check SPR.N9.FreePin.Layout.radius_product
#check SPR.N9.FreePin.Layout.Tail.cubic_floor
#check SPR.N9.Terminal.Frame.reflected_physical
#check SPR.N9.Terminal.Frame.late_balance
#check SPR.N9.FreePin.Layout.Tail.reflected_floor
#check SPR.N9.FreePin.Layout.hermite_test
#check SPR.N9.LastHermite.necessary
#check SPR.N9.LastHermite.rule
#check SPR.N9.FreePin.Layout.last_alternatives
#check SPR.N9.FreePin.Layout.nine_quarters
#check SPR.N9.FreePin.Layout.Tail.shifted_floor
#check SPR.N9.FreePin.Layout.Tail.bend_limit
#check SPR.N9.FreePin.Layout.unmarked_cost
#check SPR.N9.FreePin.Layout.sixth_projection
#check SPR.N9.FreePin.Layout.Crossing.both_windows
#check SPR.N9.NewtonBound.directions
#check SPR.N9.NewtonBound.spread
#check SPR.N9.FreePin.Layout.paired_projection
#check SPR.N9.FreePin.Layout.paired_powers
#check SPR.N9.PairedCarrier.endpoints
#check SPR.N9.StaticEnd.Pack.stable
#check SPR.N9.StaticEnd.impossible
#check SPR.N9.StaticEnd.ends
#check SPR.N9.StaticEnd.ends_circuit
#check SPR.N9.StaticEnd.Circuit.reject
#check SPR.N9.StaticEnd.Circuit.obstruction
#check SPR.N9.StaticEnd.criterion
#check SPR.N9.StaticEnd.retained
#check SPR.N9.synthesisIffNoCircuit
#check SPR.N9.StaticEnd.Grid.balance
#check SPR.N9.StaticEnd.Grid.hankel
#check SPR.N9.StaticEnd.Grid.Fits.unique
#check SPR.N9.StaticEnd.sharp_positive
#check SPR.N9.StaticEnd.sharp_nine
#check SPR.N9.StaticEnd.sharp_ends
#check SPR.N9.StaticEnd.sharp_criterion
#check SPR.N9.StaticEnd.Grid.principal
#check SPR.N9.StaticEnd.Grid.exact_test
#check SPR.N9.synthesisIffNoHankelTest
#check SPR.N9.StaticEnd.Grid.Fits.represent
#check SPR.N9.StaticEnd.Grid.Fits.diagonal
#check SPR.N9.StaticEnd.Interleave.directions
#check SPR.N9.StaticEnd.diagonal_nine
#check SPR.N9.StaticEnd.diagonal_ten
#check SPR.N9.StaticEnd.Grid.nonsingular
#check SPR.N9.StaticEnd.Grid.candidate_rows
#check SPR.N9.StaticEnd.Grid.proportional
#check SPR.N9.StaticEnd.Grid.detect
#check SPR.N9.StaticEnd.Grid.detected.admits
#check SPR.N9.StaticEnd.Grid.determinant_criterion
#check SPR.N9.synthesisIffNoDetectedGrid
#check SPR.N9.StaticEnd.Grid.positive_last
#check SPR.N9.StaticEnd.Grid.physical_last
#check SPR.N9.StaticEnd.Grid.of_synthesis
#check SPR.N9.StaticEnd.Grid.positive_criterion
#check SPR.N9.synthesisIffPositiveLast
#check SPR.N9.StaticEnd.Grid.last_expansion
#check SPR.N9.StaticEnd.Grid.ratio_minor
#check SPR.N9.StaticEnd.Grid.test_independent
#check SPR.N9.StaticEnd.Grid.test_rejects
#check SPR.N9.StaticEnd.Grid.oriented_of_synthesis
#check SPR.N9.StaticEnd.Grid.oriented_criterion
#check SPR.N9.synthesisIffCofactorSigns
#check SPR.N9.Chord9.Free.both
#check SPR.N9.Chord9.Free.drop
#check SPR.N9.Chord9.Window.exact_gap
#check SPR.N9.Chord9.squeeze
#check SPR.N9.Chord9.roots
#check SPR.N9.Chord9.Free.strengthen
#check SPR.N9.Chord9.Free.constraints
#check SPR.N9.Chord9.Free.pay_a
#check SPR.N9.Chord9.Free.pay_b
#check SPR.N9.Chord9.Free.line_neg
#check SPR.N9.Chord9.Free.pair
#check SPR.N9.Chord9.Free.five
#check SPR.N9.FifthGain.strict
#check SPR.N9.FifthGain.price
#check SPR.N9.FifthGain.odd_gap
#check SPR.N9.FifthGain.double_price
#check SPR.N9.FifthGain.second_fifth
#check SPR.N9.FifthGain.second_lock
#check SPR.N9.FifthGain.first_eighth
#check SPR.N9.FifthGain.must_fall
#check SPR.N9.FifthGain.pole
#check SPR.N9.FifthGain.lower_third
#check SPR.N9.FifthGain.upper_third
#check SPR.N9.Chord9.retain_cut
#check SPR.N9.Chord9.high_cut
#check SPR.N9.FifthGain.loss
#check SPR.N9.FifthGain.above_one
#check SPR.N9.FifthGain.late_pole
#check SPR.N9.FifthGain.square_at_pole
#check SPR.N9.FifthGain.below_half
#check SPR.N9.FifthGain.compensate
#check SPR.N9.FifthGain.must_pay
#check SPR.N9.FifthGain.true_price
#check SPR.N9.FifthGain.upper_quarter
#check SPR.N9.FifthGain.interior
#check SPR.N9.PeakPrice.remainder
#check SPR.N9.PeakPrice.crest
#check SPR.N9.PeakPrice.half_price
#check SPR.N9.PeakPrice.raw
#check SPR.N9.PeakPrice.second_bill
#check SPR.N9.PeakPrice.odd_quarter
#check SPR.N9.PeakPrice.center
#check SPR.N9.PeakPrice.mix_cost
#check SPR.N9.PeakPrice.joint_drop
#check SPR.N9.PeakPrice.joint_estimate
#check SPR.N9.PeakPrice.unit_price
#check SPR.N9.PeakPrice.spend_price
#check SPR.N9.PeakPrice.budget_cap
#check SPR.N9.PeakPrice.fourth_bill
#check SPR.N9.RiseCover.closed_test
#check SPR.N9.RiseCover.impossible
#check SPR.N9.RiseData.actual
#check SPR.N9.RiseData.fee_lower
#check SPR.N9.RiseData.joint_bound
#check SPR.N9.RiseData.bill
#check SPR.N9.RiseData.no_lift
#check SPR.N9.RiseData.fall
#check SPR.N9.PeakChart.peak
#check SPR.N9.PeakChart.even
#check SPR.N9.PeakChart.odd
#check SPR.N9.PeakChart.row_a
#check SPR.N9.PeakChart.row_b
#check SPR.N9.PeakChart.row_u
#check SPR.N9.PeakChart.row_v
#check SPR.N9.PeakChart.price
#check SPR.N9.PeakChart.large
#check SPR.N9.PeakChart.fourth
#check SPR.N9.PeakChart.third_unconditional
#check SPR.N9.PeakChart.third_separate
#check SPR.N9.PeakBand.forced
#check SPR.N9.PeakBand.physical
#check SPR.N9.PeakBand.incompatible
#check SPR.N9.PeakArc.transported
#check SPR.N9.PeakArc.falling
#check SPR.N9.PeakArc.narrow
#check SPR.N9.PeakArc.joint
#check SPR.N9.PeakArc.strict_fee
#check SPR.N9.PeakBand.displacement_cost
#check SPR.N9.PeakBand.under
#check SPR.N9.PeakBand.fall
#check SPR.N9.PeakBand.low_cost
#check SPR.N9.PeakGap.joint
#check SPR.N9.PeakGap.sum_lt
#check SPR.N9.PeakGap.physical
#check SPR.N9.Triangle.checked
#check SPR.N9.Triangle.bound
#check SPR.N9.Triangle.obstruction
#check SPR.N9.Triangle.Geometry.product
#check SPR.N9.Triangle.exclusion
#check SPR.N9.Triangle.physical
#check SPR.N9.RootFee.fee
#check SPR.N9.RootFee.first
#check SPR.N9.RootFee.second
#check SPR.N9.RootFee.third
#check SPR.N9.RootFee.fourth
#check SPR.N9.RootFee.forced
#check SPR.N9.RootFee.later
#check SPR.N9.ResiduePair.joint
#check SPR.N9.ResiduePair.bound
#check SPR.N9.PeakReserve.physical_gain
#check SPR.N9.PeakReserve.physical_spread
#check SPR.N9.PeakReserve.gain_one
#check SPR.N9.PeakReserve.sum_limit
#check SPR.N9.EarlyCharge.cut₁
#check SPR.N9.EarlyCharge.cut₂
#check SPR.N9.EarlyCharge.capped
#check SPR.N9.EarlyCharge.full
#check SPR.N9.EarlyCharge.second
#check SPR.N9.EarlyCharge.truncated
#check SPR.N9.EarlyCharge.line
#check SPR.N9.EarlyCharge.half_line
#check SPR.N9.EarlyCharge.third
#check SPR.N9.EarlyCharge.test
#check SPR.N9.EarlyCharge.pair
#check SPR.N9.EarlyCharge.both
#check SPR.N9.EarlyCharge.outer_gt
#check SPR.N9.EarlyCharge.necessary
#check SPR.N9.ThirdFloor.product_loss
#check SPR.N9.ThirdFloor.keep_eta
#check SPR.N9.ThirdFloor.Data.above
#check SPR.N9.ThirdFloor.forced
#check SPR.N9.PeakChord.raw
#check SPR.N9.PeakChord.keep
#check SPR.N9.PeakChord.odd_half
#check SPR.N9.PeakChord.third_gap
#check SPR.N9.SecantCap.paired
#check SPR.N9.SecantCap.far_compare
#check SPR.N9.SecantCap.forced
#check SPR.N9.SecantCap.normalized
#check SPR.N9.FirstSlope.loss
#check SPR.N9.FirstSlope.direct
#check SPR.N9.FirstSlope.compare
#check SPR.N9.FirstSlope.uniform
#check SPR.N9.Dyadic.cost_at
#check SPR.N9.Dyadic.lower_at
#check SPR.N9.LowWindow.physical
#check SPR.N9.LowWindow.high
#check SPR.N9.LowWindow.arc
#check SPR.N9.LowWindow.square
#check SPR.N9.WindowCalc.covered
#check SPR.N9.WindowProof.advance_valid
#check SPR.N9.WindowProof.possible_of
#check SPR.N9.WindowProof.no_model
#check SPR.N9.WindowProof.regular
#check SPR.N9.WindowProof.ends
#check SPR.N9.WindowProof.criterion
#check SPR.N9.WindowProof.witnesses
#check SPR.N9.WindowProof.count
#check SPR.N9.synthesisIffOneEnded
#check SPR.N9.OuterOdds.fourth
#check SPR.N9.OuterOdds.middle
#check SPR.N9.OuterOdds.half_gap
#check SPR.N9.OuterOdds.lower_bound
#check SPR.N9.OuterOdds.outer_sum
#check SPR.N9.OuterOdds.bill
#check SPR.N9.OuterOdds.weak_root
#check SPR.N9.OuterOdds.five_gap
#check SPR.N9.SingleScale.outer
#check SPR.N9.SingleScale.Layout.Outer.second_charge
#check SPR.N9.SingleScale.pressure
#check SPR.N9.SingleScale.volumes
#check SPR.N9.SingleChord.third
#check SPR.N9.SingleScale.Layout.chord
#check SPR.N9.SingleChord.fourth_slope
#check SPR.N9.SingleChord.fourth_limit
#check SPR.N9.SingleChord.opening
#check SPR.N9.SingleChord.room
#check SPR.N9.SingleScale.Layout.limit
#check SPR.N9.SingleWindow.window
#check SPR.N9.SingleScale.Layout.early_product
#check SPR.N9.SingleWindow.late
#check SPR.N9.SingleScale.Layout.late_cost
#check SPR.N9.SingleFifth.price
#check SPR.N9.SingleFifth.bids
#check SPR.N9.SingleFifth.bound
#check SPR.N9.SingleScale.Layout.last_form
#check SPR.N9.SingleSpread.gap
#check SPR.N9.SingleSpread.room
#check SPR.N9.SingleSpread.bound
#check SPR.N9.SingleSpread.above
#check SPR.N9.SingleTangent.tangent
#check SPR.N9.SingleTangent.three
#check SPR.N9.SingleTangent.radius
#check SPR.N9.SinglePremium.paid
#check SPR.N9.SinglePremium.eliminate
#check SPR.N9.SinglePremium.improved
#check SPR.N9.SinglePremium.strong
#check SPR.N9.SingleCalc.root_lower
#check SPR.N9.SingleCalc.root_upper
#check SPR.N9.SingleCalc.pack
#check SPR.N9.SingleCalc.covered
#check SPR.N9.SingleBill.budget
#check SPR.N9.SingleBill.Budget.strike
#check SPR.N9.SingleBill.Budget.reserve
#check SPR.N9.SingleEnclosure.physical
#check SPR.N9.SingleEnclosure.branch
#check SPR.N9.SingleEnclosure.first
#check SPR.N9.SingleEnclosure.second
#check SPR.N9.SingleEnclosure.third
#check SPR.N9.SingleRatio.return_I
#check SPR.N9.SingleRatio.cross_le
#check SPR.N9.SingleRatio.weight_le
#check SPR.N9.SingleLate.free
#check SPR.N9.SingleLate.criterion
#check SPR.N9.SingleLate.witnesses
#check SPR.N9.SingleLate.count
#check SPR.N9.SingleLate.single
#check SPR.N9.SingleLate.exclude
#check SPR.N9.SingleLate.advance_fits
#check SPR.N9.SingleLate.possible_of_fits
#check SPR.N9.synthesisIffFree
#check SPR.N9.FreeRate.ofAxis
#check SPR.N9.FreeRate.Pair.at_budget
#check SPR.N9.FreeRate.View.rates
#check SPR.N9.FreeRate.View.high_h
#check SPR.N9.FreeRate.View.high_y
#check SPR.N9.FreeRate.View.Ω_limit
#check SPR.N9.FreeRate.View.row_q
#check SPR.N9.FreeRate.View.m_upper
#check SPR.N9.FreeRate.View.m_lower
#check SPR.N9.FreeRate.View.center_lower
#check SPR.N9.FreeRate.View.center_cost
#check SPR.N9.FreeRate.View.Choice.transfer
#check SPR.N9.FreeTable.Checked.sound
#check SPR.N9.FreeTable.real_bound
#check SPR.N9.FreeGap.Map.exclude
#check SPR.N9.FreeRate.View.table
#check SPR.N9.FreeRate.View.far_exit
#check SPR.N9.NearTable.Input.result
#check SPR.N9.NearTable.ratios
#check SPR.N9.FreeRate.View.near_input
#check SPR.N9.FreeRate.View.one_nonneg
#check SPR.N9.FreeRate.View.two_nonneg
#check SPR.N9.FreeRate.View.secants
#check SPR.N9.FreeRate.View.Secant.seventh
#check SPR.N9.NearLine.eliminate
#check SPR.N9.FreeRate.View.Secant.flat_exit
#check SPR.N9.NearAngle.drop
#check SPR.N9.FreeRate.View.angle_pay
#check SPR.N9.FreeRate.View.Raised.strict
#check SPR.N9.FreeRate.View.no_low
#check SPR.N9.FreeRate.View.low_test
#check SPR.N9.FreeRate.View.lower_gain
#check SPR.N9.FreePin.Layout.upper_fourth
#check SPR.N9.FreePin.Layout.anchor
#check SPR.N9.FreePin.Layout.even_gain
#check SPR.N9.Width115.Axis.moved_spacing
#check SPR.N9.FreePin.Layout.spacing_ceiling
#check SPR.N9.FreePin.Layout.scale_floor
#check SPR.N9.FreePin.Layout.odd_late
#check SPR.N9.FreePin.Layout.core_ratio
#check SPR.N9.FreePin.Layout.core_constant
#check SPR.N9.FreePin.Layout.fifth_sixth
#check SPR.N9.FreePin.Layout.margin
#check SPR.N9.FreePin.Layout.head_limit
#check SPR.N9.Width115.Axis.third_tail
#check SPR.N9.FreePin.Layout.height_limit
#check SPR.N9.FreePin.Layout.bounded_tail
#check SPR.N9.FreePin.Layout.tail_length
#check SPR.N9.FreePin.Layout.marked_margin
#check SPR.N9.FreePin.Layout.valid_span
#check SPR.N9.FreePin.Layout.valid_cap
#check SPR.N9.FreePin.Layout.span_margin
#check SPR.N9.FreePin.Layout.price_left
#check SPR.N9.FreePin.Layout.risk_budget
#check SPR.N9.FreePin.Layout.pole_cap
#check SPR.N9.FreePin.Layout.root_disc
#check SPR.N9.FreePin.Layout.mass_limit
#check SPR.N9.FreePin.Layout.mass_slope
#check SPR.N9.FreePin.Layout.shift_paid
#check SPR.N9.FreePin.Layout.risk_shift
#check SPR.N9.FreeChord.interpolate
#check SPR.N9.FreeChord.Chord.discount
#check SPR.N9.FreeChord.Chord.seventh_eq
#check SPR.N9.FreePin.Layout.chord_cap
#check SPR.N9.FreePin.Layout.sixth_cap
#check SPR.N9.FreePin.Layout.seventh_cap
#check SPR.N9.FreePin.Layout.fifth_bill
#check SPR.N9.FreePin.Layout.sixth_value
#check SPR.N9.FreePin.Layout.seventh_value
#check SPR.N9.FreePin.Layout.joint_odd_price
#check SPR.N9.FreePin.Layout.sixth_price
#check SPR.N9.FreePin.Layout.seventh_price
#check SPR.N9.FreePin.Layout.seventh_short
#check SPR.N9.FreePin.Layout.joint_lines
#check SPR.N9.FreePin.Layout.payFactor_eq
#check SPR.N9.FreePin.Layout.fraction_premium
#check SPR.N9.FreePin.Layout.head_price
#check SPR.N9.FreePin.Layout.sixth_joint
#check SPR.N9.FreePin.Layout.seventh_joint
#check SPR.N9.FreePin.Layout.even_product_bound
#check SPR.N9.FreePin.Layout.gap_bound
#check SPR.N9.FreePin.Layout.first_reach
#check SPR.N9.FreePin.Layout.slope_bound
#check SPR.N9.FreePin.Layout.yFee_floor
#check SPR.N9.FreePin.Layout.eighth_loss
#check SPR.N9.FreePin.Layout.seventh_loss
#check SPR.N9.FreePin.Layout.eighth_square
#check SPR.N9.FreePin.Layout.seventh_square
#check SPR.N9.FreePin.Layout.shape_drop
#check SPR.N9.FreePin.Layout.shapeLoss_simple
#check SPR.N9.FreePin.Layout.floor_fifth
#check SPR.N9.FreePin.Layout.floor_sixth
#check SPR.N9.FreePin.Layout.roomCost_bound
#check SPR.N9.FreePin.Layout.odd_product_prefix
#check SPR.N9.FreePin.Layout.oddPenalty_bound
#check SPR.N9.FreePin.Layout.gain_gap
#check SPR.N9.FreePin.Layout.gain_odd
#check SPR.N9.FreePin.Layout.gain_late
#check SPR.N9.FreePin.Layout.ω_joint
#check SPR.N9.FreePin.Layout.lateScale_mix
#check SPR.N9.FreePin.Layout.room_share_s
#check SPR.N9.FreePin.Layout.simple_scale
#check SPR.N9.FreeUnit.Chart.c_disc
#check SPR.N9.FreeUnit.Chart.mass_quotient
#check SPR.N9.FreeUnit.Chart.risk_eq
#check SPR.N9.FreeUnit.Chart.eta_total
#check SPR.N9.FreeUnit.Chart.fifth_cost
#check SPR.N9.FreeUnit.Chart.short_T
#check SPR.N9.FreeUnit.Chart.w_limit
#check SPR.N9.FreeUnit.Chart.floor_eq
#check SPR.N9.FreeUnit.Chart.floor_six
#check SPR.N9.FreeUnit.Chart.ω_product
#check SPR.N9.FreeUnit.Chart.early_cap
#check SPR.N9.FreeUnit.Chart.mass_mix
#check SPR.N9.FreeUnit.Chart.κ_share
#check SPR.N9.FreeUnit.Chart.share_late
#check SPR.N9.FreeUnit.Chart.adjusted_bound
#check SPR.N9.FreeUnit.Chart.g_floor
#check SPR.N9.FreeUnit.Chart.cost_exact
#check SPR.N9.FreeUnit.Chart.cost_seed
#check SPR.N9.FreeUnit.Chart.sixth
#check SPR.N9.FreeUnit.Chart.sixth_div
#check SPR.N9.FreeUnit.Chart.tilt_bound
#check SPR.N9.FreeUnit.Chart.ep_limit
#check SPR.N9.FreeUnit.Chart.ey_limit
#check SPR.N9.FreeCalc.covered
#check SPR.N9.FreeCalc.decode
#check SPR.N9.FreeBounds.origin
#check SPR.N9.FreeBounds.branch
#check SPR.N9.FreeBounds.first
#check SPR.N9.FreeBounds.pass_first
#check SPR.N9.FreeBounds.second
#check SPR.N9.FreeBounds.pass_second
#check SPR.N9.FreeCells.tax_cap
#check SPR.N9.FreeCells.early_mass
#check SPR.N9.FreeCells.risk_lower
#check SPR.N9.FreeCells.share_lower
#check SPR.N9.FreeCells.revised_T
#check SPR.N9.FreeCells.odd_gap
#check SPR.N9.FreeCells.move_upper
#check SPR.N9.FreeCells.third
#check SPR.N9.FreeCells.early_joint
#check SPR.N9.FreeCells.fourth
#check SPR.N9.FreeCells.pass_fourth
#check SPR.N9.FreeRates.mix_length
#check SPR.N9.FreeRates.fifth
#check SPR.N9.FreeGradient.sixth
#check SPR.N9.FreeGradient.at_end
#check SPR.N9.FreeGradient.tilt_upper
#check SPR.N9.FreeFees.seventh
#check SPR.N9.FreeFees.pass_seventh
#check SPR.N9.FreeReturn.retain_low
#check SPR.N9.FreeReturn.eighth
#check SPR.N9.FreeReturn.update
#check SPR.N9.FreeEndgame.ninth
#check SPR.N9.FreeEndgame.pass_scaled
#check SPR.N9.FreeEndgame.pass_lines
#check SPR.N9.FreeEndgame.upper_r
#check SPR.N9.FreeEndgame.survives
#check SPR.N9.FreeEndgame.obstruct
#check SPR.N9.FreeEndgame.exclude
#check SPR.N9.FreeEndgame.impossible
#check SPR.N9.FreeEndgame.no_actual
#check SPR.N9.FreeEndgame.criterion
#check SPR.N9.FreeEndgame.empty
#check SPR.N9.FreeEndgame.count
#check SPR.N9.FinalFive.joint_cases
#print axioms SPR.N9.FreePin.Layout.quartic_cut
#print axioms SPR.N9.FreePin.Layout.two_exteriors
#print axioms SPR.N9.CrossedPrice.hermite
#print axioms SPR.N9.CrossedPrice.merge
#print axioms SPR.N9.CrossedPrice.compare
#print axioms SPR.N9.FreePin.Layout.crossed_test
#print axioms SPR.N9.CrossedMean.estimate
#print axioms SPR.N9.FreePin.Layout.affine_price
#print axioms SPR.N9.FreePin.Layout.affine_price_at
#print axioms SPR.N9.FreePin.Layout.shift_test
#print axioms SPR.N9.BodyTangent.margin
#print axioms SPR.N9.BodyTangent.Frame.negative
#print axioms SPR.N9.FreePin.Layout.negative_body
#print axioms SPR.N9.FreePin.Layout.gap_escape
#print axioms SPR.N9.FreePin.Layout.gap_either
#print axioms SPR.N9.FreePin.Layout.lower_drop
#print axioms SPR.N9.Terminal.Frame.late_products
#print axioms SPR.N9.ArcPair.both
#print axioms SPR.N9.ArcPair.contact
#print axioms SPR.N9.FreePin.Layout.arc_lt
#print axioms SPR.N9.FreePin.Layout.Tail.arc_slope
#print axioms SPR.N9.Pole44.Chart.slope_reduced
#print axioms SPR.N9.FreePin.Layout.slope_reduced
#print axioms SPR.N9.Twelve.Frame.Fifth.slope_bound
#print axioms SPR.N9.FreePin.Layout.Tail.root_floor
#print axioms SPR.N9.FreePin.Layout.Tail.weighted_window
#print axioms SPR.N9.ArcPair.Readings.strict
#print axioms SPR.N9.FreePin.Layout.pair_threshold
#print axioms SPR.N9.FreePin.Layout.full_gain
#print axioms SPR.N9.FreePin.Layout.price_without_lower
#print axioms SPR.N9.FreePin.Layout.projected_bill
#print axioms SPR.N9.FreePin.Layout.lower_room
#print axioms SPR.N9.FreePin.Layout.short_last
#print axioms SPR.N9.FreePin.Layout.weak_bounds
#print axioms SPR.N9.FreePin.Layout.weak_span
#print axioms SPR.N9.FreePin.Layout.weak_bill
#print axioms SPR.N9.FreePin.Layout.weak_turn
#print axioms SPR.N9.FreePin.Layout.observed_turn
#print axioms SPR.N9.FreePin.Layout.origin_turn
#print axioms SPR.N9.FreePin.Layout.odd_reading
#print axioms SPR.N9.FreePin.Layout.late_odd
#print axioms SPR.N9.FreePin.Layout.early_weak
#print axioms SPR.N9.FreePin.Layout.inside_floor
#print axioms SPR.N9.FreePin.Layout.kept_turn
#print axioms SPR.N9.SixthLine.reduction
#print axioms SPR.N9.FreePin.Layout.Tail.sixth_height
#print axioms SPR.N9.FreePin.Layout.sixth_cost
#print axioms SPR.N9.FreePin.Layout.sixth_late
#print axioms SPR.N9.FreePin.Layout.sixth_cost_at
#print axioms SPR.N9.FreePin.Layout.reject_line
#print axioms SPR.N9.LineDual.eliminate
#print axioms SPR.N9.LineDual.reject
#print axioms SPR.N9.Terminal.Frame.arc_bill
#print axioms SPR.N9.FreePin.Layout.cubic_product
#print axioms SPR.N9.FreePin.Layout.joint_interval
#print axioms SPR.N9.FreePin.Layout.fall_with_pole
#print axioms SPR.N9.FreePin.Layout.last_turn
#print axioms SPR.N9.FreePin.Layout.radius_product
#print axioms SPR.N9.FreePin.Layout.Tail.cubic_floor
#print axioms SPR.N9.Terminal.Frame.reflected_physical
#print axioms SPR.N9.Terminal.Frame.late_balance
#print axioms SPR.N9.FreePin.Layout.Tail.reflected_floor
#print axioms SPR.N9.FreePin.Layout.hermite_test
#print axioms SPR.N9.LastHermite.necessary
#print axioms SPR.N9.LastHermite.rule
#print axioms SPR.N9.FreePin.Layout.last_alternatives
#print axioms SPR.N9.FreePin.Layout.nine_quarters
#print axioms SPR.N9.FreePin.Layout.Tail.shifted_floor
#print axioms SPR.N9.FreePin.Layout.Tail.bend_limit
#print axioms SPR.N9.FreePin.Layout.unmarked_cost
#print axioms SPR.N9.FreePin.Layout.sixth_projection
#print axioms SPR.N9.FreePin.Layout.Crossing.both_windows
#print axioms SPR.N9.NewtonBound.directions
#print axioms SPR.N9.NewtonBound.spread
#print axioms SPR.N9.FreePin.Layout.paired_projection
#print axioms SPR.N9.FreePin.Layout.paired_powers
#print axioms SPR.N9.PairedCarrier.endpoints
#print axioms SPR.N9.StaticEnd.Pack.stable
#print axioms SPR.N9.StaticEnd.impossible
#print axioms SPR.N9.StaticEnd.ends
#print axioms SPR.N9.StaticEnd.ends_circuit
#print axioms SPR.N9.StaticEnd.Circuit.reject
#print axioms SPR.N9.StaticEnd.Circuit.obstruction
#print axioms SPR.N9.StaticEnd.criterion
#print axioms SPR.N9.StaticEnd.retained
#print axioms SPR.N9.synthesisIffNoCircuit
#print axioms SPR.N9.StaticEnd.Grid.balance
#print axioms SPR.N9.StaticEnd.Grid.hankel
#print axioms SPR.N9.StaticEnd.Grid.Fits.unique
#print axioms SPR.N9.StaticEnd.sharp_positive
#print axioms SPR.N9.StaticEnd.sharp_nine
#print axioms SPR.N9.StaticEnd.sharp_ends
#print axioms SPR.N9.StaticEnd.sharp_criterion
#print axioms SPR.N9.StaticEnd.Grid.principal
#print axioms SPR.N9.StaticEnd.Grid.exact_test
#print axioms SPR.N9.synthesisIffNoHankelTest
#print axioms SPR.N9.StaticEnd.Grid.Fits.represent
#print axioms SPR.N9.StaticEnd.Grid.Fits.diagonal
#print axioms SPR.N9.StaticEnd.Interleave.directions
#print axioms SPR.N9.StaticEnd.diagonal_nine
#print axioms SPR.N9.StaticEnd.diagonal_ten
#print axioms SPR.N9.StaticEnd.Grid.nonsingular
#print axioms SPR.N9.StaticEnd.Grid.candidate_rows
#print axioms SPR.N9.StaticEnd.Grid.proportional
#print axioms SPR.N9.StaticEnd.Grid.detect
#print axioms SPR.N9.StaticEnd.Grid.detected.admits
#print axioms SPR.N9.StaticEnd.Grid.determinant_criterion
#print axioms SPR.N9.synthesisIffNoDetectedGrid
#print axioms SPR.N9.StaticEnd.Grid.positive_last
#print axioms SPR.N9.StaticEnd.Grid.physical_last
#print axioms SPR.N9.StaticEnd.Grid.of_synthesis
#print axioms SPR.N9.StaticEnd.Grid.positive_criterion
#print axioms SPR.N9.synthesisIffPositiveLast
#print axioms SPR.N9.StaticEnd.Grid.last_expansion
#print axioms SPR.N9.StaticEnd.Grid.ratio_minor
#print axioms SPR.N9.StaticEnd.Grid.test_independent
#print axioms SPR.N9.StaticEnd.Grid.test_rejects
#print axioms SPR.N9.StaticEnd.Grid.oriented_of_synthesis
#print axioms SPR.N9.StaticEnd.Grid.oriented_criterion
#print axioms SPR.N9.synthesisIffCofactorSigns
#print axioms SPR.N9.Chord9.Free.both
#print axioms SPR.N9.Chord9.Free.drop
#print axioms SPR.N9.Chord9.Window.exact_gap
#print axioms SPR.N9.Chord9.squeeze
#print axioms SPR.N9.Chord9.roots
#print axioms SPR.N9.Chord9.Free.strengthen
#print axioms SPR.N9.Chord9.Free.constraints
#print axioms SPR.N9.Chord9.Free.pay_a
#print axioms SPR.N9.Chord9.Free.pay_b
#print axioms SPR.N9.Chord9.Free.line_neg
#print axioms SPR.N9.Chord9.Free.pair
#print axioms SPR.N9.Chord9.Free.five
#print axioms SPR.N9.FifthGain.strict
#print axioms SPR.N9.FifthGain.price
#print axioms SPR.N9.FifthGain.odd_gap
#print axioms SPR.N9.FifthGain.double_price
#print axioms SPR.N9.FifthGain.second_fifth
#print axioms SPR.N9.FifthGain.second_lock
#print axioms SPR.N9.FifthGain.first_eighth
#print axioms SPR.N9.FifthGain.must_fall
#print axioms SPR.N9.FifthGain.pole
#print axioms SPR.N9.FifthGain.lower_third
#print axioms SPR.N9.FifthGain.upper_third
#print axioms SPR.N9.Chord9.retain_cut
#print axioms SPR.N9.Chord9.high_cut
#print axioms SPR.N9.FifthGain.loss
#print axioms SPR.N9.FifthGain.above_one
#print axioms SPR.N9.FifthGain.late_pole
#print axioms SPR.N9.FifthGain.square_at_pole
#print axioms SPR.N9.FifthGain.below_half
#print axioms SPR.N9.FifthGain.compensate
#print axioms SPR.N9.FifthGain.must_pay
#print axioms SPR.N9.FifthGain.true_price
#print axioms SPR.N9.FifthGain.upper_quarter
#print axioms SPR.N9.FifthGain.interior
#print axioms SPR.N9.PeakPrice.remainder
#print axioms SPR.N9.PeakPrice.crest
#print axioms SPR.N9.PeakPrice.half_price
#print axioms SPR.N9.PeakPrice.raw
#print axioms SPR.N9.PeakPrice.second_bill
#print axioms SPR.N9.PeakPrice.odd_quarter
#print axioms SPR.N9.PeakPrice.center
#print axioms SPR.N9.PeakPrice.mix_cost
#print axioms SPR.N9.PeakPrice.joint_drop
#print axioms SPR.N9.PeakPrice.joint_estimate
#print axioms SPR.N9.PeakPrice.unit_price
#print axioms SPR.N9.PeakPrice.spend_price
#print axioms SPR.N9.PeakPrice.budget_cap
#print axioms SPR.N9.PeakPrice.fourth_bill
#print axioms SPR.N9.RiseCover.closed_test
#print axioms SPR.N9.RiseCover.impossible
#print axioms SPR.N9.RiseData.actual
#print axioms SPR.N9.RiseData.fee_lower
#print axioms SPR.N9.RiseData.joint_bound
#print axioms SPR.N9.RiseData.bill
#print axioms SPR.N9.RiseData.no_lift
#print axioms SPR.N9.RiseData.fall
#print axioms SPR.N9.PeakChart.peak
#print axioms SPR.N9.PeakChart.even
#print axioms SPR.N9.PeakChart.odd
#print axioms SPR.N9.PeakChart.row_a
#print axioms SPR.N9.PeakChart.row_b
#print axioms SPR.N9.PeakChart.row_u
#print axioms SPR.N9.PeakChart.row_v
#print axioms SPR.N9.PeakChart.price
#print axioms SPR.N9.PeakChart.large
#print axioms SPR.N9.PeakChart.fourth
#print axioms SPR.N9.PeakChart.third_unconditional
#print axioms SPR.N9.PeakChart.third_separate
#print axioms SPR.N9.PeakBand.forced
#print axioms SPR.N9.PeakBand.physical
#print axioms SPR.N9.PeakBand.incompatible
#print axioms SPR.N9.PeakArc.transported
#print axioms SPR.N9.PeakArc.falling
#print axioms SPR.N9.PeakArc.narrow
#print axioms SPR.N9.PeakArc.joint
#print axioms SPR.N9.PeakArc.strict_fee
#print axioms SPR.N9.PeakBand.displacement_cost
#print axioms SPR.N9.PeakBand.under
#print axioms SPR.N9.PeakBand.fall
#print axioms SPR.N9.PeakBand.low_cost
#print axioms SPR.N9.PeakGap.joint
#print axioms SPR.N9.PeakGap.sum_lt
#print axioms SPR.N9.PeakGap.physical
#print axioms SPR.N9.Triangle.checked
#print axioms SPR.N9.Triangle.bound
#print axioms SPR.N9.Triangle.obstruction
#print axioms SPR.N9.Triangle.Geometry.product
#print axioms SPR.N9.Triangle.exclusion
#print axioms SPR.N9.Triangle.physical
#print axioms SPR.N9.RootFee.fee
#print axioms SPR.N9.RootFee.first
#print axioms SPR.N9.RootFee.second
#print axioms SPR.N9.RootFee.third
#print axioms SPR.N9.RootFee.fourth
#print axioms SPR.N9.RootFee.forced
#print axioms SPR.N9.RootFee.later
#print axioms SPR.N9.ResiduePair.joint
#print axioms SPR.N9.ResiduePair.bound
#print axioms SPR.N9.PeakReserve.physical_gain
#print axioms SPR.N9.PeakReserve.physical_spread
#print axioms SPR.N9.PeakReserve.gain_one
#print axioms SPR.N9.PeakReserve.sum_limit
#print axioms SPR.N9.EarlyCharge.cut₁
#print axioms SPR.N9.EarlyCharge.cut₂
#print axioms SPR.N9.EarlyCharge.capped
#print axioms SPR.N9.EarlyCharge.full
#print axioms SPR.N9.EarlyCharge.second
#print axioms SPR.N9.EarlyCharge.truncated
#print axioms SPR.N9.EarlyCharge.line
#print axioms SPR.N9.EarlyCharge.half_line
#print axioms SPR.N9.EarlyCharge.third
#print axioms SPR.N9.EarlyCharge.test
#print axioms SPR.N9.EarlyCharge.pair
#print axioms SPR.N9.EarlyCharge.both
#print axioms SPR.N9.EarlyCharge.outer_gt
#print axioms SPR.N9.EarlyCharge.necessary
#print axioms SPR.N9.ThirdFloor.product_loss
#print axioms SPR.N9.ThirdFloor.keep_eta
#print axioms SPR.N9.ThirdFloor.Data.above
#print axioms SPR.N9.ThirdFloor.forced
#print axioms SPR.N9.PeakChord.raw
#print axioms SPR.N9.PeakChord.keep
#print axioms SPR.N9.PeakChord.odd_half
#print axioms SPR.N9.PeakChord.third_gap
#print axioms SPR.N9.SecantCap.paired
#print axioms SPR.N9.SecantCap.far_compare
#print axioms SPR.N9.SecantCap.forced
#print axioms SPR.N9.SecantCap.normalized
#print axioms SPR.N9.FirstSlope.loss
#print axioms SPR.N9.FirstSlope.direct
#print axioms SPR.N9.FirstSlope.compare
#print axioms SPR.N9.FirstSlope.uniform
#print axioms SPR.N9.Dyadic.cost_at
#print axioms SPR.N9.Dyadic.lower_at
#print axioms SPR.N9.LowWindow.physical
#print axioms SPR.N9.LowWindow.high
#print axioms SPR.N9.LowWindow.arc
#print axioms SPR.N9.LowWindow.square
#print axioms SPR.N9.WindowCalc.covered
#print axioms SPR.N9.WindowProof.advance_valid
#print axioms SPR.N9.WindowProof.possible_of
#print axioms SPR.N9.WindowProof.no_model
#print axioms SPR.N9.WindowProof.regular
#print axioms SPR.N9.WindowProof.ends
#print axioms SPR.N9.WindowProof.criterion
#print axioms SPR.N9.WindowProof.witnesses
#print axioms SPR.N9.WindowProof.count
#print axioms SPR.N9.synthesisIffOneEnded
#print axioms SPR.N9.OuterOdds.fourth
#print axioms SPR.N9.OuterOdds.middle
#print axioms SPR.N9.OuterOdds.half_gap
#print axioms SPR.N9.OuterOdds.lower_bound
#print axioms SPR.N9.OuterOdds.outer_sum
#print axioms SPR.N9.OuterOdds.bill
#print axioms SPR.N9.OuterOdds.weak_root
#print axioms SPR.N9.OuterOdds.five_gap
#print axioms SPR.N9.SingleScale.outer
#print axioms SPR.N9.SingleScale.Layout.Outer.second_charge
#print axioms SPR.N9.SingleScale.pressure
#print axioms SPR.N9.SingleScale.volumes
#print axioms SPR.N9.SingleChord.third
#print axioms SPR.N9.SingleScale.Layout.chord
#print axioms SPR.N9.SingleChord.fourth_slope
#print axioms SPR.N9.SingleChord.fourth_limit
#print axioms SPR.N9.SingleChord.opening
#print axioms SPR.N9.SingleChord.room
#print axioms SPR.N9.SingleScale.Layout.limit
#print axioms SPR.N9.SingleWindow.window
#print axioms SPR.N9.SingleScale.Layout.early_product
#print axioms SPR.N9.SingleWindow.late
#print axioms SPR.N9.SingleScale.Layout.late_cost
#print axioms SPR.N9.SingleFifth.price
#print axioms SPR.N9.SingleFifth.bids
#print axioms SPR.N9.SingleFifth.bound
#print axioms SPR.N9.SingleScale.Layout.last_form
#print axioms SPR.N9.SingleSpread.gap
#print axioms SPR.N9.SingleSpread.room
#print axioms SPR.N9.SingleSpread.bound
#print axioms SPR.N9.SingleSpread.above
#print axioms SPR.N9.SingleTangent.tangent
#print axioms SPR.N9.SingleTangent.three
#print axioms SPR.N9.SingleTangent.radius
#print axioms SPR.N9.SinglePremium.paid
#print axioms SPR.N9.SinglePremium.eliminate
#print axioms SPR.N9.SinglePremium.improved
#print axioms SPR.N9.SinglePremium.strong
#print axioms SPR.N9.SingleCalc.root_lower
#print axioms SPR.N9.SingleCalc.root_upper
#print axioms SPR.N9.SingleCalc.pack
#print axioms SPR.N9.SingleCalc.covered
#print axioms SPR.N9.SingleBill.budget
#print axioms SPR.N9.SingleBill.Budget.strike
#print axioms SPR.N9.SingleBill.Budget.reserve
#print axioms SPR.N9.SingleEnclosure.physical
#print axioms SPR.N9.SingleEnclosure.branch
#print axioms SPR.N9.SingleEnclosure.first
#print axioms SPR.N9.SingleEnclosure.second
#print axioms SPR.N9.SingleEnclosure.third
#print axioms SPR.N9.SingleRatio.return_I
#print axioms SPR.N9.SingleRatio.cross_le
#print axioms SPR.N9.SingleRatio.weight_le
#print axioms SPR.N9.SingleLate.free
#print axioms SPR.N9.SingleLate.criterion
#print axioms SPR.N9.SingleLate.witnesses
#print axioms SPR.N9.SingleLate.count
#print axioms SPR.N9.SingleLate.single
#print axioms SPR.N9.SingleLate.exclude
#print axioms SPR.N9.SingleLate.advance_fits
#print axioms SPR.N9.SingleLate.possible_of_fits
#print axioms SPR.N9.synthesisIffFree
#print axioms SPR.N9.FreeRate.ofAxis
#print axioms SPR.N9.FreeRate.Pair.at_budget
#print axioms SPR.N9.FreeRate.View.rates
#print axioms SPR.N9.FreeRate.View.high_h
#print axioms SPR.N9.FreeRate.View.high_y
#print axioms SPR.N9.FreeRate.View.Ω_limit
#print axioms SPR.N9.FreeRate.View.row_q
#print axioms SPR.N9.FreeRate.View.m_upper
#print axioms SPR.N9.FreeRate.View.m_lower
#print axioms SPR.N9.FreeRate.View.center_lower
#print axioms SPR.N9.FreeRate.View.center_cost
#print axioms SPR.N9.FreeRate.View.Choice.transfer
#print axioms SPR.N9.FreeTable.Checked.sound
#print axioms SPR.N9.FreeTable.real_bound
#print axioms SPR.N9.FreeGap.Map.exclude
#print axioms SPR.N9.FreeRate.View.table
#print axioms SPR.N9.FreeRate.View.far_exit
#print axioms SPR.N9.NearTable.Input.result
#print axioms SPR.N9.NearTable.ratios
#print axioms SPR.N9.FreeRate.View.near_input
#print axioms SPR.N9.FreeRate.View.one_nonneg
#print axioms SPR.N9.FreeRate.View.two_nonneg
#print axioms SPR.N9.FreeRate.View.secants
#print axioms SPR.N9.FreeRate.View.Secant.seventh
#print axioms SPR.N9.NearLine.eliminate
#print axioms SPR.N9.FreeRate.View.Secant.flat_exit
#print axioms SPR.N9.NearAngle.drop
#print axioms SPR.N9.FreeRate.View.angle_pay
#print axioms SPR.N9.FreeRate.View.Raised.strict
#print axioms SPR.N9.FreeRate.View.no_low
#print axioms SPR.N9.FreeRate.View.low_test
#print axioms SPR.N9.FreeRate.View.lower_gain
#print axioms SPR.N9.FreePin.Layout.upper_fourth
#print axioms SPR.N9.FreePin.Layout.anchor
#print axioms SPR.N9.FreePin.Layout.even_gain
#print axioms SPR.N9.Width115.Axis.moved_spacing
#print axioms SPR.N9.FreePin.Layout.spacing_ceiling
#print axioms SPR.N9.FreePin.Layout.scale_floor
#print axioms SPR.N9.FreePin.Layout.odd_late
#print axioms SPR.N9.FreePin.Layout.core_ratio
#print axioms SPR.N9.FreePin.Layout.core_constant
#print axioms SPR.N9.FreePin.Layout.fifth_sixth
#print axioms SPR.N9.FreePin.Layout.margin
#print axioms SPR.N9.FreePin.Layout.head_limit
#print axioms SPR.N9.Width115.Axis.third_tail
#print axioms SPR.N9.FreePin.Layout.height_limit
#print axioms SPR.N9.FreePin.Layout.bounded_tail
#print axioms SPR.N9.FreePin.Layout.tail_length
#print axioms SPR.N9.FreePin.Layout.marked_margin
#print axioms SPR.N9.FreePin.Layout.valid_span
#print axioms SPR.N9.FreePin.Layout.valid_cap
#print axioms SPR.N9.FreePin.Layout.span_margin
#print axioms SPR.N9.FreePin.Layout.price_left
#print axioms SPR.N9.FreePin.Layout.risk_budget
#print axioms SPR.N9.FreePin.Layout.pole_cap
#print axioms SPR.N9.FreePin.Layout.root_disc
#print axioms SPR.N9.FreePin.Layout.mass_limit
#print axioms SPR.N9.FreePin.Layout.mass_slope
#print axioms SPR.N9.FreePin.Layout.shift_paid
#print axioms SPR.N9.FreePin.Layout.risk_shift
#print axioms SPR.N9.FreeChord.interpolate
#print axioms SPR.N9.FreeChord.Chord.discount
#print axioms SPR.N9.FreeChord.Chord.seventh_eq
#print axioms SPR.N9.FreePin.Layout.chord_cap
#print axioms SPR.N9.FreePin.Layout.sixth_cap
#print axioms SPR.N9.FreePin.Layout.seventh_cap
#print axioms SPR.N9.FreePin.Layout.fifth_bill
#print axioms SPR.N9.FreePin.Layout.sixth_value
#print axioms SPR.N9.FreePin.Layout.seventh_value
#print axioms SPR.N9.FreePin.Layout.joint_odd_price
#print axioms SPR.N9.FreePin.Layout.sixth_price
#print axioms SPR.N9.FreePin.Layout.seventh_price
#print axioms SPR.N9.FreePin.Layout.seventh_short
#print axioms SPR.N9.FreePin.Layout.joint_lines
#print axioms SPR.N9.FreePin.Layout.payFactor_eq
#print axioms SPR.N9.FreePin.Layout.fraction_premium
#print axioms SPR.N9.FreePin.Layout.head_price
#print axioms SPR.N9.FreePin.Layout.sixth_joint
#print axioms SPR.N9.FreePin.Layout.seventh_joint
#print axioms SPR.N9.FreePin.Layout.even_product_bound
#print axioms SPR.N9.FreePin.Layout.gap_bound
#print axioms SPR.N9.FreePin.Layout.first_reach
#print axioms SPR.N9.FreePin.Layout.slope_bound
#print axioms SPR.N9.FreePin.Layout.yFee_floor
#print axioms SPR.N9.FreePin.Layout.eighth_loss
#print axioms SPR.N9.FreePin.Layout.seventh_loss
#print axioms SPR.N9.FreePin.Layout.eighth_square
#print axioms SPR.N9.FreePin.Layout.seventh_square
#print axioms SPR.N9.FreePin.Layout.shape_drop
#print axioms SPR.N9.FreePin.Layout.shapeLoss_simple
#print axioms SPR.N9.FreePin.Layout.floor_fifth
#print axioms SPR.N9.FreePin.Layout.floor_sixth
#print axioms SPR.N9.FreePin.Layout.roomCost_bound
#print axioms SPR.N9.FreePin.Layout.odd_product_prefix
#print axioms SPR.N9.FreePin.Layout.oddPenalty_bound
#print axioms SPR.N9.FreePin.Layout.gain_gap
#print axioms SPR.N9.FreePin.Layout.gain_odd
#print axioms SPR.N9.FreePin.Layout.gain_late
#print axioms SPR.N9.FreePin.Layout.ω_joint
#print axioms SPR.N9.FreePin.Layout.lateScale_mix
#print axioms SPR.N9.FreePin.Layout.room_share_s
#print axioms SPR.N9.FreePin.Layout.simple_scale
#print axioms SPR.N9.FreeUnit.Chart.c_disc
#print axioms SPR.N9.FreeUnit.Chart.mass_quotient
#print axioms SPR.N9.FreeUnit.Chart.risk_eq
#print axioms SPR.N9.FreeUnit.Chart.eta_total
#print axioms SPR.N9.FreeUnit.Chart.fifth_cost
#print axioms SPR.N9.FreeUnit.Chart.short_T
#print axioms SPR.N9.FreeUnit.Chart.w_limit
#print axioms SPR.N9.FreeUnit.Chart.floor_eq
#print axioms SPR.N9.FreeUnit.Chart.floor_six
#print axioms SPR.N9.FreeUnit.Chart.ω_product
#print axioms SPR.N9.FreeUnit.Chart.early_cap
#print axioms SPR.N9.FreeUnit.Chart.mass_mix
#print axioms SPR.N9.FreeUnit.Chart.κ_share
#print axioms SPR.N9.FreeUnit.Chart.share_late
#print axioms SPR.N9.FreeUnit.Chart.adjusted_bound
#print axioms SPR.N9.FreeUnit.Chart.g_floor
#print axioms SPR.N9.FreeUnit.Chart.cost_exact
#print axioms SPR.N9.FreeUnit.Chart.cost_seed
#print axioms SPR.N9.FreeUnit.Chart.sixth
#print axioms SPR.N9.FreeUnit.Chart.sixth_div
#print axioms SPR.N9.FreeUnit.Chart.tilt_bound
#print axioms SPR.N9.FreeUnit.Chart.ep_limit
#print axioms SPR.N9.FreeUnit.Chart.ey_limit
#print axioms SPR.N9.FreeCalc.covered
#print axioms SPR.N9.FreeCalc.decode
#print axioms SPR.N9.FreeBounds.origin
#print axioms SPR.N9.FreeBounds.branch
#print axioms SPR.N9.FreeBounds.first
#print axioms SPR.N9.FreeBounds.pass_first
#print axioms SPR.N9.FreeBounds.second
#print axioms SPR.N9.FreeBounds.pass_second
#print axioms SPR.N9.FreeCells.tax_cap
#print axioms SPR.N9.FreeCells.early_mass
#print axioms SPR.N9.FreeCells.risk_lower
#print axioms SPR.N9.FreeCells.share_lower
#print axioms SPR.N9.FreeCells.revised_T
#print axioms SPR.N9.FreeCells.odd_gap
#print axioms SPR.N9.FreeCells.move_upper
#print axioms SPR.N9.FreeCells.third
#print axioms SPR.N9.FreeCells.early_joint
#print axioms SPR.N9.FreeCells.fourth
#print axioms SPR.N9.FreeCells.pass_fourth
#print axioms SPR.N9.FreeRates.mix_length
#print axioms SPR.N9.FreeRates.fifth
#print axioms SPR.N9.FreeGradient.sixth
#print axioms SPR.N9.FreeGradient.at_end
#print axioms SPR.N9.FreeGradient.tilt_upper
#print axioms SPR.N9.FreeFees.seventh
#print axioms SPR.N9.FreeFees.pass_seventh
#print axioms SPR.N9.FreeReturn.retain_low
#print axioms SPR.N9.FreeReturn.eighth
#print axioms SPR.N9.FreeReturn.update
#print axioms SPR.N9.FreeEndgame.ninth
#print axioms SPR.N9.FreeEndgame.pass_scaled
#print axioms SPR.N9.FreeEndgame.pass_lines
#print axioms SPR.N9.FreeEndgame.upper_r
#print axioms SPR.N9.FreeEndgame.survives
#print axioms SPR.N9.FreeEndgame.obstruct
#print axioms SPR.N9.FreeEndgame.exclude
#print axioms SPR.N9.FreeEndgame.impossible
#print axioms SPR.N9.FreeEndgame.no_actual
#print axioms SPR.N9.FreeEndgame.criterion
#print axioms SPR.N9.FreeEndgame.empty
#print axioms SPR.N9.FreeEndgame.count
#print axioms SPR.N9.FinalFive.joint_cases
#check SPR.N9.Packet.count
#print axioms SPR.N9.Packet.count
#check SPR.N9.Origin.count
#print axioms SPR.N9.Origin.count
#check SPR.N9.Hub.count
#print axioms SPR.N9.Hub.count
#check SPR.N9.Horizon.count
#print axioms SPR.N9.Horizon.count
#check SPR.N9.Crown.Layout.Residual.lift
#print axioms SPR.N9.Crown.Layout.Residual.lift
#check SPR.N9.Crown.Layout.Residual.second
#print axioms SPR.N9.Crown.Layout.Residual.second
#check SPR.N9.Crown.Layout.gain
#print axioms SPR.N9.Crown.Layout.gain
#check SPR.N9.Crown.Layout.explicit_cost
#print axioms SPR.N9.Crown.Layout.explicit_cost

-- Octic synthesis, its intermediate reductions and the terminal exclusions.
#check SPR.N8.fixedParity
#print axioms SPR.N8.fixedParity
#check SPR.N8.weakZero
#print axioms SPR.N8.weakZero
#check SPR.N8.properSubbox
#print axioms SPR.N8.properSubbox
#check SPR.N8.fixedConstantProper
#print axioms SPR.N8.fixedConstantProper
#check SPR.N8.twoWeakDirections
#print axioms SPR.N8.twoWeakDirections
#check SPR.N8.Witness.constant_active
#print axioms SPR.N8.Witness.constant_active
#check SPR.N8.rigid_rows
#print axioms SPR.N8.rigid_rows
#check SPR.N8.weak_ray
#print axioms SPR.N8.weak_ray
#check SPR.N8.same_weak
#print axioms SPR.N8.same_weak
#check SPR.N8.octicFailureCases
#print axioms SPR.N8.octicFailureCases
#check SPR.N8.octicFailureIff
#print axioms SPR.N8.octicFailureIff
#check SPR.N8.weakFailureIff
#print axioms SPR.N8.weakFailureIff
#check SPR.N8.strictVertex
#print axioms SPR.N8.strictVertex
#check SPR.N8.FiniteSystem.simultaneous
#print axioms SPR.N8.FiniteSystem.simultaneous
#check SPR.N8.forced_square
#print axioms SPR.N8.forced_square
#check SPR.N8.hasSPR_of_proper_strict_corner
#print axioms SPR.N8.hasSPR_of_proper_strict_corner
#check SPR.N8.hasSPR_of_two_strict_corners
#print axioms SPR.N8.hasSPR_of_two_strict_corners
#check SPR.N8.Witness.omitted
#print axioms SPR.N8.Witness.omitted
#check SPR.N8.Infinity.widths
#print axioms SPR.N8.Infinity.widths
#check SPR.N8.Infinity.second_top
#print axioms SPR.N8.Infinity.second_top
#check SPR.N8.Infinity.reversed
#print axioms SPR.N8.Infinity.reversed
#check SPR.N8.Infinity.ordered
#print axioms SPR.N8.Infinity.ordered
#check SPR.N8.Infinity.low_pair
#print axioms SPR.N8.Infinity.low_pair
#check SPR.N8.Infinity.factors
#print axioms SPR.N8.Infinity.factors
#check SPR.N8.Infinity.signs
#print axioms SPR.N8.Infinity.signs
#check SPR.N8.Infinity.readings
#print axioms SPR.N8.Infinity.readings
#check SPR.N8.Infinity.atContact
#print axioms SPR.N8.Infinity.atContact
#check SPR.N8.Infinity.strictAtRoot
#print axioms SPR.N8.Infinity.strictAtRoot
#check SPR.N8.Infinity.axisSigns
#print axioms SPR.N8.Infinity.axisSigns
#check SPR.N8.Infinity.quarticSigns
#print axioms SPR.N8.Infinity.quarticSigns
#check SPR.N8.Infinity.cubicRoots
#print axioms SPR.N8.Infinity.cubicRoots
#check SPR.N8.Infinity.last_pair_order
#print axioms SPR.N8.Infinity.last_pair_order
#check SPR.N8.Infinity.physical_data
#print axioms SPR.N8.Infinity.physical_data
#check SPR.N8.Infinity.Model.scale_lower
#print axioms SPR.N8.Infinity.Model.scale_lower
#check SPR.N8.Infinity.Tests.positive_checked
#print axioms SPR.N8.Infinity.Tests.positive_checked
#check SPR.N8.Infinity.Tests.negative_checked
#print axioms SPR.N8.Infinity.Tests.negative_checked
#check SPR.N8.no_infinity
#print axioms SPR.N8.no_infinity
#check SPR.N8.no_infinity_witness
#print axioms SPR.N8.no_infinity_witness
#check SPR.N8.regularFailureCases
#print axioms SPR.N8.regularFailureCases
#check SPR.N8.Certificate.Sparse.sound
#print axioms SPR.N8.Certificate.Sparse.sound
#check SPR.N8.Back.High.identity
#print axioms SPR.N8.Back.High.identity
#check SPR.N8.Back.Low.identity
#print axioms SPR.N8.Back.Low.identity
#check SPR.N8.Back.Expanded.no_same
#print axioms SPR.N8.Back.Expanded.no_same
#check SPR.N8.Back.Expanded.no_switch
#print axioms SPR.N8.Back.Expanded.no_switch
#check SPR.N8.Back.negative_eq
#print axioms SPR.N8.Back.negative_eq
#check SPR.N8.Witness.mem_back
#print axioms SPR.N8.Witness.mem_back
#check SPR.N8.chordFailureCases
#print axioms SPR.N8.chordFailureCases
#check SPR.N8.Central.Data.earlier
#print axioms SPR.N8.Central.Data.earlier
#check SPR.N8.Central.Endpoints.signs
#print axioms SPR.N8.Central.Endpoints.signs
#check SPR.N8.Central.Data.separation
#print axioms SPR.N8.Central.Data.separation
#check SPR.N8.Central.no_four
#print axioms SPR.N8.Central.no_four
#check SPR.N8.Central.lists
#print axioms SPR.N8.Central.lists
#check SPR.N8.centralFailureCases
#print axioms SPR.N8.centralFailureCases
#check SPR.N8.Twin.Region.comparison
#print axioms SPR.N8.Twin.Region.comparison
#check SPR.N8.Twin.Data.separation
#print axioms SPR.N8.Twin.Data.separation
#check SPR.N8.Twin.Neighbour.conflict
#print axioms SPR.N8.Twin.Neighbour.conflict
#check SPR.N8.Twin.impossible
#print axioms SPR.N8.Twin.impossible
#check SPR.N8.Twin.lists
#print axioms SPR.N8.Twin.lists
#check SPR.N8.twinFailureCases
#print axioms SPR.N8.twinFailureCases
#check SPR.N8.Horizontal.Data.price
#print axioms SPR.N8.Horizontal.Data.price
#check SPR.N8.Horizontal.Test.tree
#print axioms SPR.N8.Horizontal.Test.tree
#check SPR.N8.Horizontal.Test.close
#print axioms SPR.N8.Horizontal.Test.close
#check SPR.N8.Horizontal.Data.impossible
#print axioms SPR.N8.Horizontal.Data.impossible
#check SPR.N8.Horizontal.impossible
#print axioms SPR.N8.Horizontal.impossible
#check SPR.N8.Horizontal.lists
#print axioms SPR.N8.Horizontal.lists
#check SPR.N8.horizontalFailureCases
#print axioms SPR.N8.horizontalFailureCases
#check SPR.N8.Fourth.chord
#print axioms SPR.N8.Fourth.chord
#check SPR.N8.Fourth.Test.close
#print axioms SPR.N8.Fourth.Test.close
#check SPR.N8.Fourth.impossible
#print axioms SPR.N8.Fourth.impossible
#check SPR.N8.Fourth.lists
#print axioms SPR.N8.Fourth.lists
#check SPR.N8.fourthFailureCases
#print axioms SPR.N8.fourthFailureCases
#check SPR.N8.Vertical.Mapped.below
#print axioms SPR.N8.Vertical.Mapped.below
#check SPR.N8.Vertical.Mapped.circle
#print axioms SPR.N8.Vertical.Mapped.circle
#check SPR.N8.Vertical.Test.close
#print axioms SPR.N8.Vertical.Test.close
#check SPR.N8.Vertical.impossible
#print axioms SPR.N8.Vertical.impossible
#check SPR.N8.Vertical.lists
#print axioms SPR.N8.Vertical.lists
#check SPR.N8.verticalFailureCases
#print axioms SPR.N8.verticalFailureCases
#check SPR.N8.Stack.Test.close
#print axioms SPR.N8.Stack.Test.close
#check SPR.N8.Stack.actual
#print axioms SPR.N8.Stack.actual
#check SPR.N8.Stack.impossible
#print axioms SPR.N8.Stack.impossible
#check SPR.N8.Stack.lists
#print axioms SPR.N8.Stack.lists
#check SPR.N8.stackFailureCases
#print axioms SPR.N8.stackFailureCases
#check SPR.N8.Five.Coordinates.radius
#print axioms SPR.N8.Five.Coordinates.radius
#check SPR.N8.Five.Data.gradient
#print axioms SPR.N8.Five.Data.gradient
#check SPR.N8.Five.Data.direct
#print axioms SPR.N8.Five.Data.direct
#check SPR.N8.Five.Data.reversed
#print axioms SPR.N8.Five.Data.reversed
#check SPR.N8.Five.lists
#print axioms SPR.N8.Five.lists
#check SPR.N8.fiveFailureCases
#print axioms SPR.N8.fiveFailureCases
#check SPR.N8.Tail56.compare
#print axioms SPR.N8.Tail56.compare
#check SPR.N8.Tail56.Price.positive
#print axioms SPR.N8.Tail56.Price.positive
#check SPR.N8.Tail56.exclude
#print axioms SPR.N8.Tail56.exclude
#check SPR.N8.Tail56.impossible
#print axioms SPR.N8.Tail56.impossible
#check SPR.N8.Tail56.lists
#print axioms SPR.N8.Tail56.lists
#check SPR.N8.tailFailureCases
#print axioms SPR.N8.tailFailureCases
#check SPR.N8.TailPeak.Frame.estimates
#print axioms SPR.N8.TailPeak.Frame.estimates
#check SPR.N8.Tail66.largeCase
#print axioms SPR.N8.Tail66.largeCase
#check SPR.N8.Slope.Record.impossible
#print axioms SPR.N8.Slope.Record.impossible
#check SPR.N8.Slope.Axis.negative
#print axioms SPR.N8.Slope.Axis.negative
#check SPR.N8.Head11.impossible
#print axioms SPR.N8.Head11.impossible
#check SPR.N8.Head11.lists
#print axioms SPR.N8.Head11.lists
#check SPR.N8.headFailureCases
#print axioms SPR.N8.headFailureCases
#check SPR.N8.Triple.forward
#print axioms SPR.N8.Triple.forward
#check SPR.N8.Triple.lists
#print axioms SPR.N8.Triple.lists
#check SPR.N8.tripleFailureCases
#print axioms SPR.N8.tripleFailureCases
#check SPR.N8.QuarticCost.reverse
#print axioms SPR.N8.QuarticCost.reverse
#check SPR.N8.QuarticCost.lists
#print axioms SPR.N8.QuarticCost.lists
#check SPR.N8.quarticFailureCases
#print axioms SPR.N8.quarticFailureCases
#check SPR.N8.Lower44.sharp
#print axioms SPR.N8.Lower44.sharp
#check SPR.N8.Price44.Test.close
#print axioms SPR.N8.Price44.Test.close
#check SPR.N8.Chord44.separation
#print axioms SPR.N8.Chord44.separation
#check SPR.N8.Bridge112.bounds
#print axioms SPR.N8.Bridge112.bounds
#check SPR.N8.Scale44.Units.early
#print axioms SPR.N8.Scale44.Units.early
#check SPR.N8.Shared44.charges
#print axioms SPR.N8.Shared44.charges
#check SPR.N8.Shared44.exclude
#print axioms SPR.N8.Shared44.exclude
#check SPR.N8.Shared44.lists
#print axioms SPR.N8.Shared44.lists
#check SPR.N8.sharedFailureCases
#print axioms SPR.N8.sharedFailureCases
#check SPR.N8.Reverse567.Frame.Data.sPrice
#print axioms SPR.N8.Reverse567.Frame.Data.sPrice
#check SPR.N8.Reverse567.Frame.Data.terminalBound
#print axioms SPR.N8.Reverse567.Frame.Data.terminalBound
#check SPR.N8.Reverse567.Frame.Data.cross
#print axioms SPR.N8.Reverse567.Frame.Data.cross
#check SPR.N8.Reverse567.Frame.Data.oddFloor
#print axioms SPR.N8.Reverse567.Frame.Data.oddFloor
#check SPR.N8.Reverse567.words
#print axioms SPR.N8.Reverse567.words
#check SPR.N8.Reverse567.reduced
#print axioms SPR.N8.Reverse567.reduced
#check SPR.N8.Reverse567.Reduced.crossingTransfer
#print axioms SPR.N8.Reverse567.Reduced.crossingTransfer
#check SPR.N8.Reverse567.Prices.conclusion
#print axioms SPR.N8.Reverse567.Prices.conclusion
#check SPR.N8.Intersection.Model.transfer
#print axioms SPR.N8.Intersection.Model.transfer
#check SPR.N8.Envelope.Axis.valid
#print axioms SPR.N8.Envelope.Axis.valid
#check SPR.N8.Envelope.Scene.Valid.terminalCost
#print axioms SPR.N8.Envelope.Scene.Valid.terminalCost
#check SPR.N8.Envelope.Scene.Valid.signSlope
#print axioms SPR.N8.Envelope.Scene.Valid.signSlope
#check SPR.N8.Envelope.atUpper
#print axioms SPR.N8.Envelope.atUpper
#check SPR.N8.Gram.ofTest
#print axioms SPR.N8.Gram.ofTest
#check SPR.N8.Panels.Panel.Verified.good
#print axioms SPR.N8.Panels.Panel.Verified.good
#check SPR.N8.Comparison.noReverse
#print axioms SPR.N8.Comparison.noReverse
#check SPR.N8.fourFailureCases
#print axioms SPR.N8.fourFailureCases
#check SPR.N8.fourSystemIff
#print axioms SPR.N8.fourSystemIff
#check SPR.N8.Upper566.profile_of_target
#print axioms SPR.N8.Upper566.profile_of_target
#check SPR.N8.Projection566.Profile.linear_fee
#print axioms SPR.N8.Projection566.Profile.linear_fee
#check SPR.N8.Projection566.Profile.cubic_fee
#print axioms SPR.N8.Projection566.Profile.cubic_fee
#check SPR.N8.Bounds566.impossible_of_checked
#print axioms SPR.N8.Bounds566.impossible_of_checked
#check SPR.N8.Atlas566.complete
#print axioms SPR.N8.Atlas566.complete
#check SPR.N8.Upper566.noDirect
#print axioms SPR.N8.Upper566.noDirect
#check SPR.N8.threeFailureCases
#print axioms SPR.N8.threeFailureCases
#check SPR.N8.threeSystemIff
#print axioms SPR.N8.threeSystemIff
#check SPR.N8.Bounds445.from_origin
#print axioms SPR.N8.Bounds445.from_origin
#check SPR.N8.Bounds445.impossible_of_checked
#print axioms SPR.N8.Bounds445.impossible_of_checked
#check SPR.N8.Lower445.impossible_of_checked
#print axioms SPR.N8.Lower445.impossible_of_checked
#check SPR.N8.Atlas445.completeNeg
#print axioms SPR.N8.Atlas445.completeNeg
#check SPR.N8.Atlas445.completePos
#print axioms SPR.N8.Atlas445.completePos
#check SPR.N8.Lower445.noRun
#print axioms SPR.N8.Lower445.noRun
#check SPR.N8.twoFailureCases
#print axioms SPR.N8.twoFailureCases
#check SPR.N8.twoSystemIff
#print axioms SPR.N8.twoSystemIff
#check SPR.N8.Source33.necessary
#print axioms SPR.N8.Source33.necessary
#check SPR.N8.Data33.Valid.product
#print axioms SPR.N8.Data33.Valid.product
#check SPR.N8.Data33.Valid.pay_early
#print axioms SPR.N8.Data33.Valid.pay_early
#check SPR.N8.Data33.Valid.high
#print axioms SPR.N8.Data33.Valid.high
#check SPR.N8.Data33.Valid.gain_pi
#print axioms SPR.N8.Data33.Valid.gain_pi
#check SPR.N8.Data33.Valid.gain_ξ
#print axioms SPR.N8.Data33.Valid.gain_ξ
#check SPR.N8.Data33.Valid.long_ξ
#print axioms SPR.N8.Data33.Valid.long_ξ
#check SPR.N8.Data33.Valid.rate_η
#print axioms SPR.N8.Data33.Valid.rate_η
#check SPR.N8.Data33.Valid.eta_gt
#print axioms SPR.N8.Data33.Valid.eta_gt
#check SPR.N8.Data33.Valid.head_valid
#print axioms SPR.N8.Data33.Valid.head_valid
#check SPR.N8.Head12.Valid.exclude_near
#print axioms SPR.N8.Head12.Valid.exclude_near
#check SPR.N8.Head12.Valid.impossible
#print axioms SPR.N8.Head12.Valid.impossible
#check SPR.N8.Data33.Valid.noSecond
#print axioms SPR.N8.Data33.Valid.noSecond
#check SPR.N8.Data33.no012
#print axioms SPR.N8.Data33.no012
#check SPR.N8.oneFailureCase
#print axioms SPR.N8.oneFailureCase
#check SPR.N8.oneSystemIff
#print axioms SPR.N8.oneSystemIff
#check SPR.N8.Data33.Valid.beta_seven
#print axioms SPR.N8.Data33.Valid.beta_seven
#check SPR.N8.Data33.Valid.unordered
#print axioms SPR.N8.Data33.Valid.unordered
#check SPR.N8.Data33.Valid.tilt_data
#print axioms SPR.N8.Data33.Valid.tilt_data
#check SPR.N8.Tail33.Tilt.B_small
#print axioms SPR.N8.Tail33.Tilt.B_small
#check SPR.N8.Tail33.Tilt.sixteenth
#print axioms SPR.N8.Tail33.Tilt.sixteenth
#check SPR.N8.Tail33.Tilt.fourteenth
#print axioms SPR.N8.Tail33.Tilt.fourteenth
#check SPR.N8.Tail33.Tilt.read_y
#print axioms SPR.N8.Tail33.Tilt.read_y
#check SPR.N8.TurnTables11.short_nonneg
#print axioms SPR.N8.TurnTables11.short_nonneg
#check SPR.N8.TurnTables11.long_nonneg
#print axioms SPR.N8.TurnTables11.long_nonneg
#check SPR.N8.Tail33.Tilt.long_interval
#print axioms SPR.N8.Tail33.Tilt.long_interval
#check SPR.N8.Tail33.Tilt.net
#print axioms SPR.N8.Tail33.Tilt.net
#check SPR.N8.Tail33.Tilt.impossible
#print axioms SPR.N8.Tail33.Tilt.impossible
#check SPR.N8.Data33.no011
#print axioms SPR.N8.Data33.no011
#check SPR.N8.robustSPR
#print axioms SPR.N8.robustSPR
#check SPR.N8.envelopeFailureCases
#print axioms SPR.N8.envelopeFailureCases
#check SPR.N8.crossingFailureCases
#print axioms SPR.N8.crossingFailureCases
#check SPR.N8.fiveSystemIff
#print axioms SPR.N8.fiveSystemIff
#check SPR.N8.full_failure_reduction
#print axioms SPR.N8.full_failure_reduction
#check SPR.N8.BandCertificate.stable
#print axioms SPR.N8.BandCertificate.stable
#check SPR.N8.Ray.of_nonneg
#print axioms SPR.N8.Ray.of_nonneg
#check SPR.N8.AlternatingRows.regular
#print axioms SPR.N8.AlternatingRows.regular
#check SPR.N8.AlternatingRows.infinity
#print axioms SPR.N8.AlternatingRows.infinity
#check SPR.N8.FiniteSystem.weak
#print axioms SPR.N8.FiniteSystem.weak
#check SPR.N8.FiniteSystem.failed
#print axioms SPR.N8.FiniteSystem.failed
#check SPR.N8.firstLoss
#print axioms SPR.N8.firstLoss
#check SPR.N8.firstLoss_surviving_word
#print axioms SPR.N8.firstLoss_surviving_word
#check SPR.N8.exact_lists
#print axioms SPR.N8.exact_lists
#check SPR.N8.Witness.offset_zero
#print axioms SPR.N8.Witness.offset_zero
#check SPR.N8.Shift.Run.both_ends
#print axioms SPR.N8.Shift.Run.both_ends
#check SPR.N8.Shift.Run.Track.strict
#print axioms SPR.N8.Shift.Run.Track.strict
#check SPR.N8.Shift.Run.Track.tail
#print axioms SPR.N8.Shift.Run.Track.tail
#check SPR.N8.Shift.Run.Track.positive
#print axioms SPR.N8.Shift.Run.Track.positive
#check SPR.N8.Shift.Run.Track.annihilates
#print axioms SPR.N8.Shift.Run.Track.annihilates
#check SPR.N8.Shift.Run.common_fraction
#print axioms SPR.N8.Shift.Run.common_fraction
#check SPR.N8.Shift.Run.common_reference
#print axioms SPR.N8.Shift.Run.common_reference
#check SPR.N8.Shift.Run.Grid.lower_pairs
#print axioms SPR.N8.Shift.Run.Grid.lower_pairs
#check SPR.N8.Shift.Run.Grid.branch_011
#print axioms SPR.N8.Shift.Run.Grid.branch_011
#check SPR.N8.Shift.Run.Grid.branch_012
#print axioms SPR.N8.Shift.Run.Grid.branch_012

#check SPR.N7.robustSPR
#print axioms SPR.N7.robustSPR
#check SPR.N7.directLastSmallProductExclusion
#print axioms SPR.N7.directLastSmallProductExclusion
#check SPR.N7.DirectLastCayleyData.first_pole_lt_one
#print axioms SPR.N7.DirectLastCayleyData.first_pole_lt_one
#check SPR.N7.DirectLastCayleyData.flat_filled_roots
#print axioms SPR.N7.DirectLastCayleyData.flat_filled_roots

#check SPR.General.Box.hasSPR_iff_zero_notMem_hull
#print axioms SPR.General.Box.hasSPR_iff_zero_notMem_hull
#check SPR.N7.firstLoss_active_axes
#print axioms SPR.N7.firstLoss_active_axes
#check SPR.N7.hasSPR_of_fixed_axis
#print axioms SPR.N7.hasSPR_of_fixed_axis
#check SPR.N7.oddWidth_div_sq_antitone
#print axioms SPR.N7.oddWidth_div_sq_antitone
#check SPR.N7.weakReference_properties
#print axioms SPR.N7.weakReference_properties
#check SPR.N7.weakReference_factor
#print axioms SPR.N7.weakReference_factor
#check SPR.N7.contact_coordinates_sorted
#print axioms SPR.N7.contact_coordinates_sorted
#check SPR.N7.exists_weakReference_contactDeterminant_eq
#print axioms SPR.N7.exists_weakReference_contactDeterminant_eq
#check SPR.N7.contact_count_eq_eight
#print axioms SPR.N7.contact_count_eq_eight
#check SPR.N7.exists_canonical_contactRows
#print axioms SPR.N7.exists_canonical_contactRows
#check SPR.N7.exists_properZero_contact_setup
#print axioms SPR.N7.exists_properZero_contact_setup
#check SPR.N7.affine_residual_two_center_sum_pos
#print axioms SPR.N7.affine_residual_two_center_sum_pos
#check SPR.General.eval_ratio_lt_of_negative_residues
#print axioms SPR.General.eval_ratio_lt_of_negative_residues
#check SPR.N7.properZero_no_five_cell_counts
#print axioms SPR.N7.properZero_no_five_cell_counts
#check SPR.N7.ProperZeroReference.remaining_contact_cell_words
#print axioms SPR.N7.ProperZeroReference.remaining_contact_cell_words
#check SPR.N7.ProperZeroReference.reciprocal_data
#print axioms SPR.N7.ProperZeroReference.reciprocal_data
#check SPR.N7.weakReference_properZero_impossible
#print axioms SPR.N7.weakReference_properZero_impossible
#check SPR.N7.firstLoss_finite_contacts
#print axioms SPR.N7.firstLoss_finite_contacts
#check SPR.N7.weakReference_remaining_types
#print axioms SPR.N7.weakReference_remaining_types
#check SPR.N7.FiniteContactWitness.comparison_corner
#print axioms SPR.N7.FiniteContactWitness.comparison_corner
#check SPR.N7.FiniteContactWitness.comparison_signs
#print axioms SPR.N7.FiniteContactWitness.comparison_signs
#check SPR.N7.selected_comparison_signs
#print axioms SPR.N7.selected_comparison_signs
#check SPR.N7.symmetric_comparison_sign
#print axioms SPR.N7.symmetric_comparison_sign
#check SPR.N7.comparison_degree_budgets
#print axioms SPR.N7.comparison_degree_budgets
#check SPR.N7.comparison_signs_at_zero_of_nonzero
#print axioms SPR.N7.comparison_signs_at_zero_of_nonzero
#check SPR.N7.comparison_signs_at_zero_of_origin
#print axioms SPR.N7.comparison_signs_at_zero_of_origin
#check SPR.N7.comparison_tail_of_degree_six
#print axioms SPR.N7.comparison_tail_of_degree_six
#check SPR.N7.comparison_tail_of_degree_seven
#print axioms SPR.N7.comparison_tail_of_degree_seven
#check SPR.N7.sign_changes_add_one_le_degree_of_origin_root
#print axioms SPR.N7.sign_changes_add_one_le_degree_of_origin_root
#check SPR.N7.sourceRootEvents_strictMono
#print axioms SPR.N7.sourceRootEvents_strictMono
#check SPR.N7.FiniteContactWitness.phase_gap
#print axioms SPR.N7.FiniteContactWitness.phase_gap
#check SPR.N7.FiniteContactWitness.phase_cells
#print axioms SPR.N7.FiniteContactWitness.phase_cells
#check SPR.N7.FiniteContactWitness.source_event_cells
#print axioms SPR.N7.FiniteContactWitness.source_event_cells
#check SPR.N7.FiniteContactWitness.mem_candidatePhaseWords
#print axioms SPR.N7.FiniteContactWitness.mem_candidatePhaseWords
#check SPR.N7.FiniteContactWitness.first_height_at_endpoint
#print axioms SPR.N7.FiniteContactWitness.first_height_at_endpoint
#check SPR.N7.candidatePhaseWords_sizes
#print axioms SPR.N7.candidatePhaseWords_sizes
#check SPR.N7.shared_root_same_parity
#print axioms SPR.N7.shared_root_same_parity
#check SPR.N7.source_root_strict_pairing
#print axioms SPR.N7.source_root_strict_pairing
#check SPR.N7.FiniteContactWitness.shared_contact_unselected
#print axioms SPR.N7.FiniteContactWitness.shared_contact_unselected
#check SPR.N7.physicalTrace_event_pattern
#print axioms SPR.N7.physicalTrace_event_pattern
#check SPR.N7.phaseWordSurvivesCached_eq
#print axioms SPR.N7.phaseWordSurvivesCached_eq
#check SPR.N7.materializedVisit_rejected_of_count_test
#print axioms SPR.N7.materializedVisit_rejected_of_count_test
#check SPR.N7.sourceAxis_sign_at_root
#print axioms SPR.N7.sourceAxis_sign_at_root
#check SPR.N7.ReferencePhase.comparison_signs_at_root
#print axioms SPR.N7.ReferencePhase.comparison_signs_at_root
#check SPR.N7.FiniteContactWitness.comparison_readout
#print axioms SPR.N7.FiniteContactWitness.comparison_readout
#check SPR.N7.comparison_readout_open_trace
#print axioms SPR.N7.comparison_readout_open_trace
#check SPR.N7.physicalPositionThrough_eq_add
#print axioms SPR.N7.physicalPositionThrough_eq_add
#check SPR.N7.sourceEvent_root_guards
#print axioms SPR.N7.sourceEvent_root_guards
#check SPR.N7.FiniteContactWitness.word_event_readings
#print axioms SPR.N7.FiniteContactWitness.word_event_readings
#check SPR.N7.SieveChanges.Realizes.advance
#print axioms SPR.N7.SieveChanges.Realizes.advance
#check SPR.N7.SieveChanges.Realizes.count_add_one_le_degree
#print axioms SPR.N7.SieveChanges.Realizes.count_add_one_le_degree
#check SPR.N7.phaseWordSurvives_of_path
#print axioms SPR.N7.phaseWordSurvives_of_path
#check SPR.N7.widthComparison_coeff_six
#print axioms SPR.N7.widthComparison_coeff_six
#check SPR.N7.widthComparison_ne_zero
#print axioms SPR.N7.widthComparison_ne_zero
#check SPR.N7.exists_physicalEdge
#print axioms SPR.N7.exists_physicalEdge
#check SPR.N7.exists_physical_sampledWalk
#print axioms SPR.N7.exists_physical_sampledWalk
#check SPR.N7.physicalComparison_endpoint_budget
#print axioms SPR.N7.physicalComparison_endpoint_budget
#check SPR.N7.FiniteContactWitness.phaseWord_mem_remaining
#print axioms SPR.N7.FiniteContactWitness.phaseWord_mem_remaining
#check SPR.N7.firstLoss_survivingPhaseWord
#print axioms SPR.N7.firstLoss_survivingPhaseWord
#check SPR.N7.FiniteContactWitness.corner_of_word_entry
#print axioms SPR.N7.FiniteContactWitness.corner_of_word_entry
#check SPR.N7.interior_core_spectrum_shape
#print axioms SPR.N7.interior_core_spectrum_shape
#check SPR.N7.interior_core_spectrum_nonneg
#print axioms SPR.N7.interior_core_spectrum_nonneg
#check SPR.N7.FiniteContactWitness.interior_core_spectrum_zero
#print axioms SPR.N7.FiniteContactWitness.interior_core_spectrum_zero
#check SPR.N7.interior_corner_add_odd_width
#print axioms SPR.N7.interior_corner_add_odd_width
#check SPR.N7.eightTailChartPrice_reflection
#print axioms SPR.N7.eightTailChartPrice_reflection
#check SPR.N7.eightTail_width_contradiction
#print axioms SPR.N7.eightTail_width_contradiction
#check SPR.N7.eightTail_spectral_modulus_gt
#print axioms SPR.N7.eightTail_spectral_modulus_gt
#check SPR.N7.eightTail_spectral_exclusion
#print axioms SPR.N7.eightTail_spectral_exclusion
#check SPR.N7.eightTail_three_contact_factor
#print axioms SPR.N7.eightTail_three_contact_factor
#check SPR.N7.eightTail_two_contact_residual
#print axioms SPR.N7.eightTail_two_contact_residual
#check SPR.N7.weak_spectrum_two_contact_residual
#print axioms SPR.N7.weak_spectrum_two_contact_residual
#check SPR.N7.eightTail_residual_root_alternatives
#print axioms SPR.N7.eightTail_residual_root_alternatives
#check SPR.N7.eightTail_exclusion_of_lower_contacts
#print axioms SPR.N7.eightTail_exclusion_of_lower_contacts
#check SPR.N7.FiniteContactWitness.interior_word_row_geometry
#print axioms SPR.N7.FiniteContactWitness.interior_word_row_geometry
#check SPR.N7.FiniteContactWitness.word_row_geometry
#print axioms SPR.N7.FiniteContactWitness.word_row_geometry
#check SPR.N7.infinity_reference_core_geometry
#print axioms SPR.N7.infinity_reference_core_geometry
#check SPR.N7.origin_reference_core_geometry
#print axioms SPR.N7.origin_reference_core_geometry
#check SPR.N7.eightTail_word_impossible
#print axioms SPR.N7.eightTail_word_impossible
#check SPR.N7.oddWidth_quadratic_gt_early_price
#print axioms SPR.N7.oddWidth_quadratic_gt_early_price
#check SPR.N7.oddWidth_late_ratio_ge_quadratic
#print axioms SPR.N7.oddWidth_late_ratio_ge_quadratic
#check SPR.N7.poleSum_two_exchanges_pos
#print axioms SPR.N7.poleSum_two_exchanges_pos
#check SPR.N7.twoExchange_exclusion_of_corner_spectra
#print axioms SPR.N7.twoExchange_exclusion_of_corner_spectra
#check SPR.N7.twoExchange_word_impossible
#print axioms SPR.N7.twoExchange_word_impossible
#check SPR.N7.cubicWidth_hermite_le_late_price
#print axioms SPR.N7.cubicWidth_hermite_le_late_price
#check SPR.N7.reciprocal_twoExchange_word_impossible
#print axioms SPR.N7.reciprocal_twoExchange_word_impossible
#check SPR.N7.projectiveCubicWidth_decrease_signs
#print axioms SPR.N7.projectiveCubicWidth_decrease_signs
#check SPR.N7.reciprocal_projective_word_impossible
#print axioms SPR.N7.reciprocal_projective_word_impossible
#check SPR.N7.projectiveBase_price_of_quadratic_contacts
#print axioms SPR.N7.projectiveBase_price_of_quadratic_contacts
#check SPR.N7.oddWidth_projective_price_of_spectra
#print axioms SPR.N7.oddWidth_projective_price_of_spectra
#check SPR.N7.projective_word_impossible
#print axioms SPR.N7.projective_word_impossible
#check SPR.N7.septic_reflected_cell_roots
#print axioms SPR.N7.septic_reflected_cell_roots
#check SPR.N7.balanced_residual_of_corner_spectra
#print axioms SPR.N7.balanced_residual_of_corner_spectra
#check SPR.N7.balanced_word_impossible
#print axioms SPR.N7.balanced_word_impossible
#check SPR.N7.reciprocal_balanced_word_impossible
#print axioms SPR.N7.reciprocal_balanced_word_impossible
#check SPR.N7.FiniteContactWitness.firstHeightPositive_of_interior
#print axioms SPR.N7.FiniteContactWitness.firstHeightPositive_of_interior
#check SPR.N7.directHeadResidue_strict_compare
#print axioms SPR.N7.directHeadResidue_strict_compare
#check SPR.N7.twoPole_price_of_corner_roots
#print axioms SPR.N7.twoPole_price_of_corner_roots
#check SPR.N7.twoPole_width_hermite_lt_early_price
#print axioms SPR.N7.twoPole_width_hermite_lt_early_price
#check SPR.N7.width_hermite_gt_twoPole_early_price
#print axioms SPR.N7.width_hermite_gt_twoPole_early_price
#check SPR.N7.twoPole_residual_monoOn
#print axioms SPR.N7.twoPole_residual_monoOn
#check SPR.N7.twoPole_exclusion_of_corner_spectra_and_late_contacts
#print axioms SPR.N7.twoPole_exclusion_of_corner_spectra_and_late_contacts
#check SPR.N7.infinity_balanced_word_impossible
#print axioms SPR.N7.infinity_balanced_word_impossible
#check SPR.N7.origin_balanced_word_impossible
#print axioms SPR.N7.origin_balanced_word_impossible
#check SPR.N7.reversed_oddWidth_logDerivative_charge
#print axioms SPR.N7.reversed_oddWidth_logDerivative_charge
#check SPR.N7.reversed_oddWidth_two_contact_charge
#print axioms SPR.N7.reversed_oddWidth_two_contact_charge
#check SPR.N7.reversed_lateContact_ratio_gt
#print axioms SPR.N7.reversed_lateContact_ratio_gt
#check SPR.N7.FiniteContactWitness.reflected_origin_moments
#print axioms SPR.N7.FiniteContactWitness.reflected_origin_moments
#check SPR.N7.remainingPhaseWords_eq_catalogue
#print axioms SPR.N7.remainingPhaseWords_eq_catalogue
#check SPR.N7.firstLoss_physicalLayouts
#print axioms SPR.N7.firstLoss_physicalLayouts
#check SPR.N7.FiniteContactWitness.directFiveSpectra_of_word
#print axioms SPR.N7.FiniteContactWitness.directFiveSpectra_of_word
#check SPR.N7.DirectFiveSpectra.polePrice_order
#print axioms SPR.N7.DirectFiveSpectra.polePrice_order
#check SPR.N7.DirectFiveSpectra.strict_costs
#print axioms SPR.N7.DirectFiveSpectra.strict_costs
#check SPR.N7.DirectFiveSpectra.headResidual_pos
#print axioms SPR.N7.DirectFiveSpectra.headResidual_pos
#check SPR.N7.DirectFiveSpectra.reference_eq_directHermite
#print axioms SPR.N7.DirectFiveSpectra.reference_eq_directHermite
#check SPR.N7.direct_five_collision_gain_neg
#print axioms SPR.N7.direct_five_collision_gain_neg
#check SPR.N7.DirectFiveJets.hasDerivAt_curve
#print axioms SPR.N7.DirectFiveJets.hasDerivAt_curve
#check SPR.N7.DirectFiveJets.hasDerivAt_fixed_head_relative
#print axioms SPR.N7.DirectFiveJets.hasDerivAt_fixed_head_relative
#check SPR.N7.DirectFiveJets.hasDerivAt_headShift
#print axioms SPR.N7.DirectFiveJets.hasDerivAt_headShift
#check SPR.N7.cubic_direct_root_windows
#print axioms SPR.N7.cubic_direct_root_windows
#check SPR.N7.DirectFiveJets.lastGain_ne_zero_of_right
#print axioms SPR.N7.DirectFiveJets.lastGain_ne_zero_of_right
#check SPR.N7.DirectFiveJets.shift_gain_strictMonoOn
#print axioms SPR.N7.DirectFiveJets.shift_gain_strictMonoOn
#check SPR.N7.DirectFiveJets.relative_monoOn
#print axioms SPR.N7.DirectFiveJets.relative_monoOn
#check SPR.N7.DirectFiveSpectra.physicalHeadLevel_start
#print axioms SPR.N7.DirectFiveSpectra.physicalHeadLevel_start
#check SPR.N7.DirectFiveSpectra.physical_lowerValue_start
#print axioms SPR.N7.DirectFiveSpectra.physical_lowerValue_start
#check SPR.N7.DirectFiveGeometry.isOpen_regularSet
#print axioms SPR.N7.DirectFiveGeometry.isOpen_regularSet
#check SPR.N7.exists_left_transport_endpoint
#print axioms SPR.N7.exists_left_transport_endpoint
#check SPR.N7.DirectFiveGeometry.exists_terminal
#print axioms SPR.N7.DirectFiveGeometry.exists_terminal
#check SPR.N7.DirectFiveGeometry.Terminal.strict_costs
#print axioms SPR.N7.DirectFiveGeometry.Terminal.strict_costs
#check SPR.N7.DirectFiveSpectra.physical_terminal_with_costs
#print axioms SPR.N7.DirectFiveSpectra.physical_terminal_with_costs
#check SPR.N7.DirectFiveGeometry.lowerPolynomial_contacts
#print axioms SPR.N7.DirectFiveGeometry.lowerPolynomial_contacts
#check SPR.N7.DirectFiveGeometry.Terminal.reduced_lower_nonneg
#print axioms SPR.N7.DirectFiveGeometry.Terminal.reduced_lower_nonneg
#check SPR.N7.DirectFiveGeometry.Terminal.positive_shift_saturated
#print axioms SPR.N7.DirectFiveGeometry.Terminal.positive_shift_saturated
#check SPR.N7.DirectFiveGeometry.Terminal.zero_shift_quadratic
#print axioms SPR.N7.DirectFiveGeometry.Terminal.zero_shift_quadratic
#check SPR.N7.direct_three_pole_price_at_zero
#print axioms SPR.N7.direct_three_pole_price_at_zero
#check SPR.N7.DirectFiveGeometry.Terminal.zero_shift_origin_head
#print axioms SPR.N7.DirectFiveGeometry.Terminal.zero_shift_origin_head
#check SPR.N7.direct_four_point_cubic_comparison
#print axioms SPR.N7.direct_four_point_cubic_comparison
#check SPR.N7.direct_sqrt_cubic_third_bound
#print axioms SPR.N7.direct_sqrt_cubic_third_bound
#check SPR.N7.cubicRootProductThird_le
#print axioms SPR.N7.cubicRootProductThird_le
#check SPR.N7.direct_sqrt_four_point_bound
#print axioms SPR.N7.direct_sqrt_four_point_bound
#check SPR.N7.DirectFiveGeometry.Terminal.positive_shift_impossible
#print axioms SPR.N7.DirectFiveGeometry.Terminal.positive_shift_impossible
#check SPR.N7.DirectFiveSpectra.physical_zero_shift_terminal
#print axioms SPR.N7.DirectFiveSpectra.physical_zero_shift_terminal
#check SPR.N7.half_axis_monic_quadratic_cases
#print axioms SPR.N7.half_axis_monic_quadratic_cases
#check SPR.N7.DirectFiveGeometry.ReducedChart.spectrum_difference
#print axioms SPR.N7.DirectFiveGeometry.ReducedChart.spectrum_difference
#check SPR.N7.DirectFiveGeometry.ReducedChart.nonpositive_roots_impossible
#print axioms SPR.N7.DirectFiveGeometry.ReducedChart.nonpositive_roots_impossible
#check SPR.N7.direct_middle_square_linear_coeff
#print axioms SPR.N7.direct_middle_square_linear_coeff
#check SPR.N7.DirectFiveGeometry.ReducedChart.positive_double_root_impossible
#print axioms SPR.N7.DirectFiveGeometry.ReducedChart.positive_double_root_impossible
#check SPR.N7.DirectFiveSpectra.physical_definite_terminal
#print axioms SPR.N7.DirectFiveSpectra.physical_definite_terminal
#check SPR.N7.DirectFiveGeometry.ReducedChart.definite_chart
#print axioms SPR.N7.DirectFiveGeometry.ReducedChart.definite_chart
#check SPR.N7.fiveContactPolynomial_factor
#print axioms SPR.N7.fiveContactPolynomial_factor
#check SPR.N7.direct_reciprocal_width_factor
#print axioms SPR.N7.direct_reciprocal_width_factor
#check SPR.N7.large_reciprocal_cofactor_bound
#print axioms SPR.N7.large_reciprocal_cofactor_bound
#check SPR.N7.small_reciprocal_cofactor_bound
#print axioms SPR.N7.small_reciprocal_cofactor_bound
#check SPR.N7.DirectFiveGeometry.DefiniteChart.width_gate
#print axioms SPR.N7.DirectFiveGeometry.DefiniteChart.width_gate
#check SPR.N7.DirectFiveGeometry.DefiniteChart.impossible
#print axioms SPR.N7.DirectFiveGeometry.DefiniteChart.impossible
#check SPR.N7.directFive_word_impossible
#print axioms SPR.N7.directFive_word_impossible
#check SPR.N7.firstLoss_oneEnd_physicalLayouts
#print axioms SPR.N7.firstLoss_oneEnd_physicalLayouts
#check SPR.N7.FiniteContactWitness.infinity_growth_rows
#print axioms SPR.N7.FiniteContactWitness.infinity_growth_rows
#check SPR.N7.infinityGrowthSpectrum_difference
#print axioms SPR.N7.infinityGrowthSpectrum_difference
#check SPR.N7.FiniteContactWitness.infinity_growth_spectra
#print axioms SPR.N7.FiniteContactWitness.infinity_growth_spectra
#check SPR.N7.InfinityGrowthSpectra.strict_price
#print axioms SPR.N7.InfinityGrowthSpectra.strict_price
#check SPR.N7.InfinityGrowthSpectra.residual_shape_of_price
#print axioms SPR.N7.InfinityGrowthSpectra.residual_shape_of_price
#check SPR.N7.InfinityGrowthSpectra.strict_tail_price
#print axioms SPR.N7.InfinityGrowthSpectra.strict_tail_price
#check SPR.N7.FiniteContactWitness.origin_growth_rows
#print axioms SPR.N7.FiniteContactWitness.origin_growth_rows
#check SPR.N7.FiniteContactWitness.origin_growth_spectra
#print axioms SPR.N7.FiniteContactWitness.origin_growth_spectra
#check SPR.N7.originGrowthSpectrum_top_difference
#print axioms SPR.N7.originGrowthSpectrum_top_difference
#check SPR.N7.OriginGrowthSpectra.strict_price
#print axioms SPR.N7.OriginGrowthSpectra.strict_price
#check SPR.N7.OriginGrowthSpectra.strict_tail_price
#print axioms SPR.N7.OriginGrowthSpectra.strict_tail_price
#check SPR.N7.growth_tail_last_root_bound
#print axioms SPR.N7.growth_tail_last_root_bound
#check SPR.N7.growthProjective_spectrum_identity
#print axioms SPR.N7.growthProjective_spectrum_identity
#check SPR.N7.growthProjective_ratio_value
#print axioms SPR.N7.growthProjective_ratio_value
#check SPR.N7.growth_singlePole_normalized_identity
#print axioms SPR.N7.growth_singlePole_normalized_identity
#check SPR.N7.singlePole_price_numerator
#print axioms SPR.N7.singlePole_price_numerator
#check SPR.N7.singlePole_price_negative_sample
#print axioms SPR.N7.singlePole_price_negative_sample
#check SPR.N7.singlePole_price_two_roots
#print axioms SPR.N7.singlePole_price_two_roots
#check SPR.N7.singlePoleBaseline_of_growth
#print axioms SPR.N7.singlePoleBaseline_of_growth
#check SPR.N7.growth_retained_price
#print axioms SPR.N7.growth_retained_price
#check SPR.N7.singlePole_joint_price_lines
#print axioms SPR.N7.singlePole_joint_price_lines
#check SPR.N7.SinglePoleBaseline.width_moment_equation
#print axioms SPR.N7.SinglePoleBaseline.width_moment_equation
#check SPR.N7.singlePole_moment_forces_gamma
#print axioms SPR.N7.singlePole_moment_forces_gamma
#check SPR.N7.SinglePoleBaseline.half_distance
#print axioms SPR.N7.SinglePoleBaseline.half_distance
#check SPR.N7.FiniteContactWitness.infinity_growth_singlePole
#print axioms SPR.N7.FiniteContactWitness.infinity_growth_singlePole
#check SPR.N7.FiniteContactWitness.origin_growth_singlePole
#print axioms SPR.N7.FiniteContactWitness.origin_growth_singlePole
#check SPR.N7.firstLoss_lastWord_or_singlePole
#print axioms SPR.N7.firstLoss_lastWord_or_singlePole
#check SPR.N7.firstLoss_remaining_width_faces
#print axioms SPR.N7.firstLoss_remaining_width_faces
#check SPR.N7.FiniteContactWitness.direct_last_even_face
#print axioms SPR.N7.FiniteContactWitness.direct_last_even_face
#check SPR.N7.FiniteContactWitness.direct_last_odd_face
#print axioms SPR.N7.FiniteContactWitness.direct_last_odd_face
#check SPR.N7.SinglePoleBaseline.motion_exit
#print axioms SPR.N7.SinglePoleBaseline.motion_exit
#check SPR.N7.SinglePoleMotionExit.terminal_cases
#print axioms SPR.N7.SinglePoleMotionExit.terminal_cases
#check SPR.N7.singlePole_geometry_shift
#print axioms SPR.N7.singlePole_geometry_shift
#check SPR.N7.midpointWidth_chord
#print axioms SPR.N7.midpointWidth_chord
#check SPR.N7.singlePole_endpoint_mass
#print axioms SPR.N7.singlePole_endpoint_mass
#check SPR.N7.singlePole_price_le_of_residual_transport
#print axioms SPR.N7.singlePole_price_le_of_residual_transport
#check SPR.N7.MidpointFiber.pure_or_square
#print axioms SPR.N7.MidpointFiber.pure_or_square
#check SPR.N7.SinglePoleBaseline.pure_midpoint_or_square
#print axioms SPR.N7.SinglePoleBaseline.pure_midpoint_or_square
#check SPR.N7.SinglePoleMotionExit.square_width_face
#print axioms SPR.N7.SinglePoleMotionExit.square_width_face
#check SPR.N7.SinglePoleBaseline.pure_midpoint_or_width_face
#print axioms SPR.N7.SinglePoleBaseline.pure_midpoint_or_width_face
#check SPR.N7.SinglePoleMotionExit.pure_midpoint_impossible
#print axioms SPR.N7.SinglePoleMotionExit.pure_midpoint_impossible
#check SPR.N7.SinglePoleBaseline.real_square_width_face
#print axioms SPR.N7.SinglePoleBaseline.real_square_width_face
#check SPR.N7.SinglePoleMotionExit.squarePrice_actual_window
#print axioms SPR.N7.SinglePoleMotionExit.squarePrice_actual_window
#check SPR.N7.squarePrice_width_readout
#print axioms SPR.N7.squarePrice_width_readout
#check SPR.N7.SinglePoleMotionExit.squareFaceChart_exists
#print axioms SPR.N7.SinglePoleMotionExit.squareFaceChart_exists
#check SPR.N7.SquarePriceFaceChart.zero_constant_signs
#print axioms SPR.N7.SquarePriceFaceChart.zero_constant_signs
#check SPR.N7.SquarePriceFaceChart.exterior_limit
#print axioms SPR.N7.SquarePriceFaceChart.exterior_limit
#check SPR.N7.SquarePriceFaceChart.infinite_prices
#print axioms SPR.N7.SquarePriceFaceChart.infinite_prices
#check SPR.N7.InfiniteSquareActualPrices.cube_signs
#print axioms SPR.N7.InfiniteSquareActualPrices.cube_signs
#check SPR.N7.directResidual_first_contact_gt_one
#print axioms SPR.N7.directResidual_first_contact_gt_one
#check SPR.N7.directResidual_conjugate_constant_lt_one
#print axioms SPR.N7.directResidual_conjugate_constant_lt_one
#check SPR.N7.directResidual_recover_width
#print axioms SPR.N7.directResidual_recover_width
#check SPR.N7.directResidual_conjugate_from_width
#print axioms SPR.N7.directResidual_conjugate_from_width
#check SPR.N7.DirectLastSourceRoots.normalized_chart
#print axioms SPR.N7.DirectLastSourceRoots.normalized_chart
#check SPR.N7.DirectLastNormalizedChart.cayley_data
#print axioms SPR.N7.DirectLastNormalizedChart.cayley_data
#check SPR.N7.DirectLastCayleyData.root_bounds
#print axioms SPR.N7.DirectLastCayleyData.root_bounds
#check SPR.N7.EndpointCertificate.infinitePacked_eval
#print axioms SPR.N7.EndpointCertificate.infinitePacked_eval
#check SPR.N7.directPhysical_residual_decreasing
#print axioms SPR.N7.directPhysical_residual_decreasing
#check SPR.N7.EndpointCertificate.zeroWidth_packed_pair_exclusion
#print axioms SPR.N7.EndpointCertificate.zeroWidth_packed_pair_exclusion
#check SPR.N7.EndpointCertificate.zeroWidth_upperLeft_affine_impossible
#print axioms SPR.N7.EndpointCertificate.zeroWidth_upperLeft_affine_impossible
#check SPR.N7.EndpointCertificate.zeroWidth_upperLeft_both_checked
#print axioms SPR.N7.EndpointCertificate.zeroWidth_upperLeft_both_checked
#check SPR.N7.EndpointCertificate.infiniteSquare_limit_exclusion_of_chart_checks
#print axioms SPR.N7.EndpointCertificate.infiniteSquare_limit_exclusion_of_chart_checks
#check SPR.N7.EndpointCertificate.infiniteSquare_limit_exclusion
#print axioms SPR.N7.EndpointCertificate.infiniteSquare_limit_exclusion
#check SPR.N7.EndpointCertificate.zeroEndPricePolynomial_pos
#print axioms SPR.N7.EndpointCertificate.zeroEndPricePolynomial_pos
#check SPR.N7.EndpointCertificate.zeroEnd_strict_ratio_on_region
#print axioms SPR.N7.EndpointCertificate.zeroEnd_strict_ratio_on_region
#check SPR.N7.LastWordZeroConstantFactor.actual_early_angles
#print axioms SPR.N7.LastWordZeroConstantFactor.actual_early_angles
#check SPR.N7.zeroConstantFlatWidth_endpoint_bound
#print axioms SPR.N7.zeroConstantFlatWidth_endpoint_bound
#check SPR.N7.lastWordFlat_two_heights
#print axioms SPR.N7.lastWordFlat_two_heights
#check SPR.N7.lastWord_normalized_head_prices
#print axioms SPR.N7.lastWord_normalized_head_prices
#check SPR.N7.lastWordFlat_physical_heights
#print axioms SPR.N7.lastWordFlat_physical_heights
#check SPR.N7.lastWordFlat_pole_readout
#print axioms SPR.N7.lastWordFlat_pole_readout
#check SPR.N7.LastWordZeroConstantFactor.actual_flat_spectra
#print axioms SPR.N7.LastWordZeroConstantFactor.actual_flat_spectra
#check SPR.N7.lastWord_source_height_weights
#print axioms SPR.N7.lastWord_source_height_weights
#check SPR.N7.lastWord_actual_chord
#print axioms SPR.N7.lastWord_actual_chord
#check SPR.N7.EndpointCertificate.directEndPrice_pos
#print axioms SPR.N7.EndpointCertificate.directEndPrice_pos
#check SPR.N7.directEnd_comparison
#print axioms SPR.N7.directEnd_comparison
#check SPR.N7.FiniteContactWitness.direct_last_actual_chord
#print axioms SPR.N7.FiniteContactWitness.direct_last_actual_chord
#check SPR.N7.FiniteContactWitness.origin_last_actual_chord
#print axioms SPR.N7.FiniteContactWitness.origin_last_actual_chord
#check SPR.N7.FiniteContactWitness.direct_last_even_motion
#print axioms SPR.N7.FiniteContactWitness.direct_last_even_motion
#check SPR.N7.FiniteContactWitness.origin_last_even_motion
#print axioms SPR.N7.FiniteContactWitness.origin_last_even_motion
#check SPR.N7.lastWordLatePhysical_interpolation_cost
#print axioms SPR.N7.lastWordLatePhysical_interpolation_cost
#check SPR.N7.LastWordZeroConstantChart.physical_residual
#print axioms SPR.N7.LastWordZeroConstantChart.physical_residual
#check SPR.N7.DirectLastNormalizedChart.physical_residual
#print axioms SPR.N7.DirectLastNormalizedChart.physical_residual
#check SPR.N7.zeroConstant_first_two_pole_readings
#print axioms SPR.N7.zeroConstant_first_two_pole_readings
#check SPR.N7.LastWordZeroConstantFactor.reject_short
#print axioms SPR.N7.LastWordZeroConstantFactor.reject_short
#check SPR.N7.FiniteContactWitness.origin_last_zeroConstant_long
#print axioms SPR.N7.FiniteContactWitness.origin_last_zeroConstant_long
#check SPR.N7.FiniteContactWitness.direct_last_zeroConstant_long
#print axioms SPR.N7.FiniteContactWitness.direct_last_zeroConstant_long
#check SPR.N7.directEnd_long_window_payment
#print axioms SPR.N7.directEnd_long_window_payment
#check SPR.N7.LastWordPhysicalChargeReadout.origin_compensation
#print axioms SPR.N7.LastWordPhysicalChargeReadout.origin_compensation
#check SPR.N7.originLast_small_window
#print axioms SPR.N7.originLast_small_window
#check SPR.N7.lastWord_zeroConstant_scaled_pole_bounds
#print axioms SPR.N7.lastWord_zeroConstant_scaled_pole_bounds
#check SPR.N7.lastWordLateHeightSlope_decreases
#print axioms SPR.N7.lastWordLateHeightSlope_decreases
#check SPR.N7.lastWord_late_cross_charge
#print axioms SPR.N7.lastWord_late_cross_charge
#check SPR.N7.DirectLastCayleyData.flat_residual_decreasing
#print axioms SPR.N7.DirectLastCayleyData.flat_residual_decreasing
#check SPR.N7.directPhysical_endpoint_curvature
#print axioms SPR.N7.directPhysical_endpoint_curvature
#check SPR.N7.DirectLastNormalizedChart.affine_factors
#print axioms SPR.N7.DirectLastNormalizedChart.affine_factors
#check SPR.N7.lastWord_early_root_distance_gt
#print axioms SPR.N7.lastWord_early_root_distance_gt
#check SPR.N7.originLast_late_gap_of_compensated_product
#print axioms SPR.N7.originLast_late_gap_of_compensated_product
#check SPR.N7.originLast_last_after_filled_offsets
#print axioms SPR.N7.originLast_last_after_filled_offsets
#check SPR.N7.robustSPR_of_endpoint_exclusions
#print axioms SPR.N7.robustSPR_of_endpoint_exclusions
#check SPR.N7.EndpointCertificate.zeroConstantSquareExclusion
#print axioms SPR.N7.EndpointCertificate.zeroConstantSquareExclusion
#check SPR.N7.LastWordZeroConstantFactor.long_readout
#print axioms SPR.N7.LastWordZeroConstantFactor.long_readout
#check SPR.N7.LastWordZeroConstantLongReadout.reject
#print axioms SPR.N7.LastWordZeroConstantLongReadout.reject
#check SPR.N7.originLastWordExclusion
#print axioms SPR.N7.originLastWordExclusion
#check SPR.N7.FiniteContactWitness.direct_last_zeroConstant_impossible
#print axioms SPR.N7.FiniteContactWitness.direct_last_zeroConstant_impossible
#check SPR.N7.directLast_large_product_fee
#print axioms SPR.N7.directLast_large_product_fee
#check SPR.N7.FiniteContactWitness.direct_last_large_product_impossible
#print axioms SPR.N7.FiniteContactWitness.direct_last_large_product_impossible
#check SPR.N7.DirectLastNormalizedChart.first_after_center
#print axioms SPR.N7.DirectLastNormalizedChart.first_after_center
#check SPR.N7.robustSPR_of_direct_small_product_exclusion
#print axioms SPR.N7.robustSPR_of_direct_small_product_exclusion
#check SPR.N7.robustSPR_of_direct_positive_constant_exclusion
#print axioms SPR.N7.robustSPR_of_direct_positive_constant_exclusion
#check SPR.N7.robustSPR_of_last_word_exclusions
#print axioms SPR.N7.robustSPR_of_last_word_exclusions
#check SPR.N7.EndpointCertificate.zeroPriceCubeL_exact
#print axioms SPR.N7.EndpointCertificate.zeroPriceCubeL_exact
#check SPR.N7.EndpointCertificate.zeroPriceCubeJ_exact
#print axioms SPR.N7.EndpointCertificate.zeroPriceCubeJ_exact
#check SPR.N7.EndpointCertificate.zeroPriceCubeB_nonpos
#print axioms SPR.N7.EndpointCertificate.zeroPriceCubeB_nonpos
#check SPR.N7.EndpointCertificate.zeroWidth_face_exclusion_of_chart_checks
#print axioms SPR.N7.EndpointCertificate.zeroWidth_face_exclusion_of_chart_checks
#check SPR.N7.EndpointCertificate.zeroWidth_chart_pair_impossible
#print axioms SPR.N7.EndpointCertificate.zeroWidth_chart_pair_impossible
#check SPR.N7.DirectLastSourceRoots.definite_residual
#print axioms SPR.N7.DirectLastSourceRoots.definite_residual
#check SPR.N7.FiniteContactWitness.origin_last_source_roots
#print axioms SPR.N7.FiniteContactWitness.origin_last_source_roots
#check SPR.N7.directResidual_product
#print axioms SPR.N7.directResidual_product
#check SPR.N7.directFilledQuadratic_root_bound
#print axioms SPR.N7.directFilledQuadratic_root_bound
#check SPR.N7.lastWord_seven_resolvent
#print axioms SPR.N7.lastWord_seven_resolvent
#check SPR.N7.FiniteContactWitness.direct_last_height
#print axioms SPR.N7.FiniteContactWitness.direct_last_height
#check SPR.N7.FiniteContactWitness.origin_last_height
#print axioms SPR.N7.FiniteContactWitness.origin_last_height
#check SPR.N7.lastWord_height_two_atom_gate
#print axioms SPR.N7.lastWord_height_two_atom_gate
#check SPR.N7.lastWord_early_charge_lower
#print axioms SPR.N7.lastWord_early_charge_lower
#check SPR.N7.lastWordCayleySextic_contact
#print axioms SPR.N7.lastWordCayleySextic_contact
#check SPR.N7.lastWord_width_cubic_readout
#print axioms SPR.N7.lastWord_width_cubic_readout
#check SPR.N7.lastWord_definite_residual_scale
#print axioms SPR.N7.lastWord_definite_residual_scale
#check SPR.N7.FiniteContactWitness.direct_last_upper_jets
#print axioms SPR.N7.FiniteContactWitness.direct_last_upper_jets
#check SPR.N7.FiniteContactWitness.origin_last_upper_jets
#print axioms SPR.N7.FiniteContactWitness.origin_last_upper_jets
#check SPR.N7.lastWord_early_log_of_actual_jet
#print axioms SPR.N7.lastWord_early_log_of_actual_jet
#check SPR.N7.OriginLastSourceRoots.definite_residual
#print axioms SPR.N7.OriginLastSourceRoots.definite_residual
#check SPR.N7.lastWord_late_atom
#print axioms SPR.N7.lastWord_late_atom
#check SPR.N7.directResidual_endpointG_pos
#print axioms SPR.N7.directResidual_endpointG_pos
#check SPR.N7.originLast_upper_cross_gap
#print axioms SPR.N7.originLast_upper_cross_gap
#check SPR.N7.hasDerivAt_directHermite_last_root
#print axioms SPR.N7.hasDerivAt_directHermite_last_root
#check SPR.N7.hasDerivAt_directHermite_shift
#print axioms SPR.N7.hasDerivAt_directHermite_shift
#check SPR.N7.directHermite_last_root_gain
#print axioms SPR.N7.directHermite_last_root_gain
#check SPR.N7.directHermite_shift_gain
#print axioms SPR.N7.directHermite_shift_gain
#check SPR.N7.direct_five_fixed_head_slack
#print axioms SPR.N7.direct_five_fixed_head_slack
#check SPR.N7.direct_five_fixed_head_variation
#print axioms SPR.N7.direct_five_fixed_head_variation
#check SPR.N7.EndpointCertificate.controls_eval
#print axioms SPR.N7.EndpointCertificate.controls_eval
#check SPR.N7.EndpointCertificate.controls_pos
#print axioms SPR.N7.EndpointCertificate.controls_pos
#check SPR.N7.EndpointCertificate.zeroEndExpansion_eval
#print axioms SPR.N7.EndpointCertificate.zeroEndExpansion_eval
#check SPR.N7.EndpointCertificate.zeroEnd_parameters_on_cube
#print axioms SPR.N7.EndpointCertificate.zeroEnd_parameters_on_cube
#check SPR.N7.EndpointCertificate.zeroEndComplement_checked
#print axioms SPR.N7.EndpointCertificate.zeroEndComplement_checked
#check SPR.N7.EndpointCertificate.zeroEndComplement_pos
#print axioms SPR.N7.EndpointCertificate.zeroEndComplement_pos
#check SPR.N7.EndpointCertificate.zeroEnd_numerator_identity
#print axioms SPR.N7.EndpointCertificate.zeroEnd_numerator_identity
#check SPR.N7.EndpointCertificate.zeroEnd_ratio_bound
#print axioms SPR.N7.EndpointCertificate.zeroEnd_ratio_bound
#check SPR.N7.EndpointCertificate.zeroEnd_radical_lower_on_region
#print axioms SPR.N7.EndpointCertificate.zeroEnd_radical_lower_on_region
#check SPR.N7.EndpointCertificate.zeroEnd_region_of_late_bounds
#print axioms SPR.N7.EndpointCertificate.zeroEnd_region_of_late_bounds
#check SPR.General.Box.hasSPR_of_contact_direction
#print axioms SPR.General.Box.hasSPR_of_contact_direction
#check SPR.General.weak_contact_axis_values_ne_zero
#print axioms SPR.General.weak_contact_axis_values_ne_zero
#check SPR.General.existsUnique_contact_height
#print axioms SPR.General.existsUnique_contact_height
#check SPR.General.pairing_of_contact_height
#print axioms SPR.General.pairing_of_contact_height
#check SPR.General.card_pairing_contacts_le
#print axioms SPR.General.card_pairing_contacts_le

#check SPR.N10.Direct.counterexample
#print axioms SPR.N10.Direct.counterexample
#check SPR.N10.Direct.not_P
#print axioms SPR.N10.Direct.not_P
#check SPR.General.Direct.counterexample
#print axioms SPR.General.Direct.counterexample
#check SPR.General.Direct.not_P
#print axioms SPR.General.Direct.not_P
#check SPR.General.Direct.uniformWideSynthesis
#print axioms SPR.General.Direct.uniformWideSynthesis
#check SPR.General.Direct.uniformHurwitzRadiusBound
#print axioms SPR.General.Direct.uniformHurwitzRadiusBound
#check SPR.General.RadiusBound.reflectedSlope_residue_bound
#print axioms SPR.General.RadiusBound.reflectedSlope_residue_bound
#check SPR.General.RadiusBound.axis_budgets
#print axioms SPR.General.RadiusBound.axis_budgets
#check SPR.General.RadiusBound.center_numerator_axes
#print axioms SPR.General.RadiusBound.center_numerator_axes
#check SPR.General.LowerCertificate.next
#print axioms SPR.General.LowerCertificate.next
#check SPR.General.rational_counterexample_of_failure
#print axioms SPR.General.rational_counterexample_of_failure
#check SPR.N10.lower_seed
#print axioms SPR.N10.lower_seed
#check SPR.N10.full_column_rank
#print axioms SPR.N10.full_column_rank
#check SPR.N10.positive_dependence
#print axioms SPR.N10.positive_dependence
#check SPR.N10.rational_positive_dependence
#print axioms SPR.N10.rational_positive_dependence
#check SPR.N10.actualVertex_injective
#print axioms SPR.N10.actualVertex_injective
#check SPR.N10.frequency_sq
#print axioms SPR.N10.frequency_sq

#check SPR.Polytope.Direct.classification
#print axioms SPR.Polytope.Direct.classification
#check SPR.Polytope.classification_table
#print axioms SPR.Polytope.classification_table
#check SPR.Polytope.requested_degree_classification
#print axioms SPR.Polytope.requested_degree_classification
#check SPR.Polytope.upper_classification
#print axioms SPR.Polytope.upper_classification
#check SPR.Polytope.cubic_triangle_quartic
#print axioms SPR.Polytope.cubic_triangle_quartic
#check SPR.Polytope.CubicSynthesis.weak_strictification
#print axioms SPR.Polytope.CubicSynthesis.weak_strictification
#check SPR.Polytope.CubicSynthesis.synthesis
#print axioms SPR.Polytope.CubicSynthesis.synthesis

#check SPR.Polytope.lower_classification
#print axioms SPR.Polytope.lower_classification
#check SPR.Polytope.same_classification
#print axioms SPR.Polytope.same_classification
#check SPR.Polytope.at_most_two_three_degrees
#print axioms SPR.Polytope.at_most_two_three_degrees

#check SPR.Polytope.lower_classification_necessary
#print axioms SPR.Polytope.lower_classification_necessary
#check SPR.Polytope.upper_classification_necessary
#print axioms SPR.Polytope.upper_classification_necessary
#check SPR.Polytope.CubicFourVertices.counterexample
#print axioms SPR.Polytope.CubicFourVertices.counterexample

#check SPR.Polytope.Transfer.higher_counterexample
#print axioms SPR.Polytope.Transfer.higher_counterexample
#check SPR.Polytope.higher_three_degrees_failure
#print axioms SPR.Polytope.higher_three_degrees_failure

#check SPR.Polytope.WeakSeed.no_nonzero_weak
#print axioms SPR.Polytope.WeakSeed.no_nonzero_weak
#check SPR.Polytope.WeakSeed.stable
#print axioms SPR.Polytope.WeakSeed.stable
#check SPR.Polytope.WeakSeed.no_nonzero_weak_pairing
#print axioms SPR.Polytope.WeakSeed.no_nonzero_weak_pairing
#check SPR.Polytope.WeakSeed.no_nonzero_odd_boundary
#print axioms SPR.Polytope.WeakSeed.no_nonzero_odd_boundary

#check SPR.Polytope.low_order_classification
#print axioms SPR.Polytope.low_order_classification
#check SPR.Polytope.at_most_two_same_degree
#print axioms SPR.Polytope.at_most_two_same_degree
#check SPR.Polytope.CubicTriangle.counterexample
#print axioms SPR.Polytope.CubicTriangle.counterexample
#check SPR.Polytope.quartic_three_degrees_failure
#print axioms SPR.Polytope.quartic_three_degrees_failure
#check SPR.Polytope.quadratic_dvd_of_axis_zero
#print axioms SPR.Polytope.quadratic_dvd_of_axis_zero

#check SPR.Polytope.QuarticTriangle.counterexample
#print axioms SPR.Polytope.QuarticTriangle.counterexample
#check SPR.Polytope.QuarticTriangle.affine_independent
#print axioms SPR.Polytope.QuarticTriangle.affine_independent

/-!
# Build-time axiom audit

This module is a default library root. Every theorem under `SPR` is
checked transitively; an unexpected axiom causes `lake build` to fail.
The proof uses only the standard propositional-extensionality, choice and
quotient axioms. No external process supplies a proof to the kernel.
-/

#check SPR.DegreeNecessity.sextic_counterexample
#print axioms SPR.DegreeNecessity.sextic_counterexample
#check SPR.DegreeNecessity.no_nonzero_weak
#print axioms SPR.DegreeNecessity.no_nonzero_weak

#check SPR.Segment.Direct.robustSPR
#print axioms SPR.Segment.Direct.robustSPR
#check SPR.Segment.Interpolation.positive_ratio_interpolation
#print axioms SPR.Segment.Interpolation.positive_ratio_interpolation
#check SPR.Segment.weak_synthesis
#print axioms SPR.Segment.weak_synthesis

#check SPR.N4.Direct.robustSPR
#print axioms SPR.N4.Direct.robustSPR
#check SPR.N5.Direct.robustSPR
#print axioms SPR.N5.Direct.robustSPR
#check SPR.N6.Direct.robustSPR_fixedEven
#print axioms SPR.N6.Direct.robustSPR_fixedEven
#check SPR.N6.Direct.robustSPR_fixedOdd
#print axioms SPR.N6.Direct.robustSPR_fixedOdd
#check SPR.N6.Direct.robustSPR_fixedSecondFourth
#print axioms SPR.N6.Direct.robustSPR_fixedSecondFourth
#check SPR.N6.Direct.robustSPR_relativeWidth
#print axioms SPR.N6.Direct.robustSPR_relativeWidth
#check SPR.N6.Direct.robustSPR_fixedConstant
#print axioms SPR.N6.Direct.robustSPR_fixedConstant
#check SPR.N6.EvenGeometry.candidate_upper_inner_pos
#print axioms SPR.N6.EvenGeometry.candidate_upper_inner_pos
#check SPR.N6.EvenGeometry.candidate_lower_first_pos
#print axioms SPR.N6.EvenGeometry.candidate_lower_first_pos
#check SPR.N6.EvenGeometry.candidate_lower_central_pos
#print axioms SPR.N6.EvenGeometry.candidate_lower_central_pos
#check SPR.N6.synthesis_of_remaining_tail_certificates
#print axioms SPR.N6.synthesis_of_remaining_tail_certificates
#check SPR.N6.synthesis_of_remaining_weak_tail_certificates
#print axioms SPR.N6.synthesis_of_remaining_weak_tail_certificates
#check SPR.N6.WeakTailCertificates.synthesis
#print axioms SPR.N6.WeakTailCertificates.synthesis
#check SPR.N6.synthesis_of_remaining_ratio_certificates
#print axioms SPR.N6.synthesis_of_remaining_ratio_certificates
#check SPR.N6.synthesis_of_remaining_weak_tails_outside_relative_width
#print axioms SPR.N6.synthesis_of_remaining_weak_tails_outside_relative_width
#check SPR.N6.EvenGeometry.ratio_eq_upper_iff
#print axioms SPR.N6.EvenGeometry.ratio_eq_upper_iff
#check SPR.N6.EvenGeometry.ratio_quotient_eval
#print axioms SPR.N6.EvenGeometry.ratio_quotient_eval
#check SPR.N6.LocalCertificates.synthesis
#print axioms SPR.N6.LocalCertificates.synthesis
#check SPR.N6.EvenGeometry.residualLower_pos_of_ge_A
#print axioms SPR.N6.EvenGeometry.residualLower_pos_of_ge_A
#check SPR.N6.EvenGeometry.candidate_at_C_pos
#print axioms SPR.N6.EvenGeometry.candidate_at_C_pos
#check SPR.N6.EvenGeometry.residualUpper_pos
#print axioms SPR.N6.EvenGeometry.residualUpper_pos
#check SPR.N6.EvenGeometry.cleared_lower_source
#print axioms SPR.N6.EvenGeometry.cleared_lower_source
#check SPR.N6.EvenGeometry.ratio_source_degree
#print axioms SPR.N6.EvenGeometry.ratio_source_degree
#check SPR.N6.EvenGeometry.candidate_strict_at_odd_zero
#print axioms SPR.N6.EvenGeometry.candidate_strict_at_odd_zero
#check SPR.N6.synthesis_of_universal_local_certificates
#print axioms SPR.N6.synthesis_of_universal_local_certificates

#check SPR.N6.EvenGeometry.high_first_two_ratio_entries
#print axioms SPR.N6.EvenGeometry.high_first_two_ratio_entries

#check SPR.N6.EvenGeometry.high_core_ratio_concave
#print axioms SPR.N6.EvenGeometry.high_core_ratio_concave
#check SPR.N6.EvenGeometry.low_core_ratio_concave
#print axioms SPR.N6.EvenGeometry.low_core_ratio_concave
#check SPR.N6.EvenGeometry.low_core_first_nonnegative
#print axioms SPR.N6.EvenGeometry.low_core_first_nonnegative
#check SPR.N6.EvenGeometry.synthesis_of_upper_ratio_cores
#print axioms SPR.N6.EvenGeometry.synthesis_of_upper_ratio_cores
-- Both upper-ratio bands, the real orthant sign test, and the physical root source.
#check SPR.N6.Tail.DigitSign.orthant
#print axioms SPR.N6.Tail.DigitSign.orthant
#check SPR.N6.Tail.UpperRatio.chart_nonnegative
#print axioms SPR.N6.Tail.UpperRatio.chart_nonnegative
#check SPR.N6.Tail.UpperRatio.frequency_identity
#print axioms SPR.N6.Tail.UpperRatio.frequency_identity
#check SPR.N6.OuterParameters.upper_ratio_sign
#print axioms SPR.N6.OuterParameters.upper_ratio_sign
#check SPR.N6.synthesis_from_upper_ratio_tails
#print axioms SPR.N6.synthesis_from_upper_ratio_tails
#check SPR.N6.Direct.robustSPR
#print axioms SPR.N6.Direct.robustSPR

set_option maxHeartbeats 0 in
-- Traverse whole dependency graphs, including the large finite octic certificates.
open Lean in
run_cmd do
  let env ← getEnv
  let closure (root : Name) : Elab.Command.CommandElabM NameSet := do
    let mut todo := #[root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      unless seen.contains n do
        seen := seen.insert n
        if let some c := env.find? n then
          for dep in c.getUsedConstantsAsSet do
            if (`SPR).isPrefixOf (privateToUserName dep) then todo := todo.push dep
    return seen
  let nonic ← closure `SPR.N9.robustSPR
  for n in #[`SPR.N9.robustSPRExact, `SPR.N9.synthesisIffFree, `SPR.N9.FinalFive.trichotomy,
      `SPR.N9.WindowProof.regular, `SPR.N9.SingleLate.single, `SPR.N9.FreeEndgame.no_actual,
      `SPR.N9.FreePin.direct_chart, `SPR.N9.FreePin.reciprocal_chart,
      `SPR.N9.WindowCalc.covered, `SPR.N9.SingleCalc.covered, `SPR.N9.FreeCalc.covered,
      `SPR.N9.FreeEndgame.survives, `SPR.N9.FreeBounds.branch, `SPR.N9.FreeReturn.update,
      `SPR.N9.FreeGradient.tilt_upper, `SPR.N9.FreeCells.early_joint] do
    unless nonic.contains n do throwError "Missing nonic synthesis dependency {n}"
  logInfo "Nonic synthesis reaches the three final exclusions and both physical orientations."
  let octic ← closure `SPR.N8.robustSPR
  for n in #[`SPR.N8.octicFailureCases, `SPR.N8.crossingFailureCases,
      `SPR.N8.Reverse567.Prices.conclusion, `SPR.N8.Comparison.noReverse,
      `SPR.N8.Projection566.Profile.linear_fee,
      `SPR.N8.Upper566.noDirect, `SPR.N8.Atlas566.complete,
      `SPR.N8.Lower445.noRun, `SPR.N8.Atlas445.completeNeg, `SPR.N8.Atlas445.completePos,
      `SPR.N8.Source33.necessary, `SPR.N8.Data33.no012, `SPR.N8.Data33.no011,
      `SPR.N8.Tail33.Tilt.long_interval, `SPR.N8.Tail33.Tilt.impossible] do
    unless octic.contains n do throwError "Missing octic synthesis dependency {n}"
  logInfo "Octic synthesis reaches the crossing transfer and all five final exclusions."
  let quintic ← closure `SPR.N5.Direct.robustSPR
  let quinticNames := quintic.toList.map privateToUserName
  for n in #[`SPR.N5.Direct.synthesis_from_root_bands, `SPR.N5.Direct.RootBands.synthesis,
      `SPR.N5.Direct.Box5.exists_stable_fullWidth_expansion, `SPR.N5.Direct.Box5.rootBands,
      `SPR.N5.Direct.bandNumerator, `SPR.N5.Direct.band_pairing_pos,
      `SPR.N5.Direct.odd_band_residual, `SPR.nested_quadratics,
      `SPR.N5.Direct.numeratorPoly_degree, `SPR.N5.Direct.general_frequencySPR_iff] do
    unless quinticNames.contains n do throwError "Missing quintic synthesis dependency {n}"
  for mod in env.header.moduleNames do
    if #[`SPR.N5.Algebra, `SPR.N5.Classification, `SPR.N5.Comparisons, `SPR.N5.Contacts,
        `SPR.N5.Interpolation, `SPR.N5.Synthesis.CertificateExclusion,
        `SPR.N5.Critical.FullWidthCritical].any (·.isPrefixOf mod) then
      throwError "Retired quintic certificate module still imported {mod}"
  let seen ← closure `SPR.N6.Direct.robustSPR
  for name in #[`SPR.N6.synthesis_from_upper_ratio_tails,
      `SPR.N6.OuterParameters.upper_ratio_sign, `SPR.N6.Tail.UpperRatio.normalized_sign,
      `SPR.N6.Tail.UpperRatio.chart_nonnegative, `SPR.N6.Tail.DigitSign.orthant,
      `SPR.N6.Tail.UpperRatio.frequency_identity, `SPR.N6.Tail.UpperRatio.poleCore_eq_source,
      `SPR.N6.EvenGeometry.synthesis_of_upper_ratio_cores,
      `SPR.N6.EvenGeometry.high_core_first_nonnegative, `SPR.N6.Tail.LowFirstCentroid.nonnegative,
      `SPR.N6.Box6.fixed_even_synthesis, `SPR.N6.raw_upper_residual_pos,
      `SPR.N6.Tail.HighZero.first_nonnegative, `SPR.N6.Tail.RatioConcavity.outer_gap_le,
      `SPR.N6.EvenGeometry.candidate_lower_first_pos, `SPR.N6.FirstBand.source_positive,
      `SPR.N6.FirstBand.GapPolynomial.positive, `SPR.N6.UpperInner.positive_of_slack_remainder] do
    unless seen.contains name do throwError "Missing root dependency {name}"
  let sexticNames := seen.toList.map privateToUserName
  unless sexticNames.contains `SPR.N6.Tail.HighZero.moment_identity do
    throwError "Missing high first-ratio contact moment identity"
  if sexticNames.contains `SPR.N6.EvenGeometry.middle_nonnegative then
    throwError "The sextic root reopened the auxiliary middle-ratio sign"
  for pair in ["00", "01", "02", "10", "11", "12"] do
    for stem in ["identity", "nonnegative"] do
      let old := Name.str `SPR.N6.Tail.HighZero (stem ++ pair)
      if env.contains old then throwError "Retired high-frequency declaration {old}"
  let mut branches : Nat := 0
  for n in seen do
    let u := privateToUserName n
    if (`SPR.N6.Tail.UpperRatio).isPrefixOf u then
      if let .str _ leaf := u then
        if leaf.startsWith "highLeft" || leaf.startsWith "lowLeft" ||
            leaf.startsWith "highRight" || leaf.startsWith "lowRight" then
          branches := branches+1
    if (`SPR.N6.Tail.CoreEndpoint).isPrefixOf u then throwError "Old certificate used {u}"
  unless branches == 16 do throwError "Expected 16 closed tests, found {branches}"
  let innerControls := seen.toList.filter fun n =>
    if let .str _ leaf := n then
      (`SPR.N6.UpperInner).isPrefixOf n && leaf.startsWith "entry" && leaf.endsWith "_pos"
    else false
  unless innerControls.length == 30 do
    throwError "Expected 30 distinct upper-inner controls, found {innerControls.length}"
  for mod in env.header.moduleNames do
    if (`SPR.N6.Algebra.Tail.CoreEndpoint).isPrefixOf mod ||
        mod == `SPR.N6.Algebra.UpperResidualCertificate || mod == `SPR.N6.Algebra.FirstBand.Split ||
        (mod.getPrefix == `SPR.N6.Algebra.FirstBand && mod.getString!.startsWith "Entry") then
      throwError "Retired certificate module still imported {mod}"
  for n in seen do
    let u := privateToUserName n
    if let .str ns leaf := u then
      if ns == `SPR.N6.OuterParameters &&
          (leaf == "first_high_core_coefficient" || leaf == "first_low_core_coefficient" ||
          ((leaf.startsWith "high" || leaf.startsWith "low") &&
            leaf.endsWith "_coeff_nonnegative")) then
        throwError "Old upper-ratio coefficient theorem still reachable {u}"
  logInfo "Quintic root uses stable expansion, ordered root bands and one explicit numerator."
  logInfo "Sextic root uses the first high contact moment identity, the two upper tails, \
    16 tail signs, first-band gap positivity, \
    and geometric upper-residual positivity. Retired certificate modules are absent."

set_option maxHeartbeats 0 in
-- Traverse the complete imported theorem graph, including all generated helper proofs.
run_cmd do
  let env ← Lean.getEnv
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut segmentChecked : Nat := 0
  let mut fourthOrderChecked : Nat := 0
  let mut sixthOrderChecked : Nat := 0
  let mut nonicChecked : Nat := 0
  let mut lossChecked : Nat := 0
  let nonicModules := env.header.moduleNames.filter (fun n ↦ (`SPR.N9).isPrefixOf n)
  let lossModules := env.header.moduleNames.filter (fun n ↦ (`SPR.General.Loss).isPrefixOf n)
  if nonicModules.size < 3916 || lossModules.size < 26 then
    throwError "Incomplete graph, nonic {nonicModules.size}, first loss {lossModules.size}"
  Lean.logInfo m!"Nonic modules imported {nonicModules.size}, first loss {lossModules.size}"
  let mut octicChecked : Nat := 0
  let octicModules := env.header.moduleNames.filter (fun n ↦ (`SPR.N8).isPrefixOf n)
  if octicModules.size < 2035 then
    throwError "Incomplete octic module graph, imported {octicModules.size} modules"
  Lean.logInfo m!"Octic modules imported {octicModules.size}"
  let mut degreeNecessityChecked : Nat := 0
  let mut privateChecked : Nat := 0
  let mut radiusBoundChecked : Nat := 0
  for (name, info) in env.constants.toList do
    -- Private names carry a module/hash prefix. Normalize only for selection;
    -- collect dependencies using the actual internal declaration name.
    let userName := Lean.privateToUserName name
    if (`SPR).isPrefixOf userName && info.isTheorem then
      for axiomName in (← Lean.collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      checked := checked + 1
      if (`SPR.DegreeNecessity).isPrefixOf userName then
        degreeNecessityChecked := degreeNecessityChecked + 1
      if (`SPR.General.RadiusBound).isPrefixOf userName then
        radiusBoundChecked := radiusBoundChecked + 1
      if (`SPR.Segment).isPrefixOf userName then
        segmentChecked := segmentChecked + 1
      if (`SPR.N4).isPrefixOf userName then
        fourthOrderChecked := fourthOrderChecked + 1
      if userName != name then
        privateChecked := privateChecked + 1
      if (`SPR.N6).isPrefixOf userName then
        sixthOrderChecked := sixthOrderChecked + 1
      if (`SPR.N8).isPrefixOf userName then
        octicChecked := octicChecked + 1
      if (`SPR.N9).isPrefixOf userName then
        nonicChecked := nonicChecked + 1
      if (`SPR.General.Loss).isPrefixOf userName then
        lossChecked := lossChecked + 1
  if nonicChecked < 43182 || lossChecked < 313 then
    throwError "Incomplete theorem audit, nonic {nonicChecked}, first loss {lossChecked}"
  Lean.logInfo m!"Nonic checked declarations {nonicChecked}, first loss {lossChecked}"
  if octicChecked < 38355 then
    throwError "Incomplete octic import, audited only {octicChecked} theorems"
  Lean.logInfo m!"Octic checked declarations {octicChecked}, including unrestricted synthesis"
  if degreeNecessityChecked < 35 then
    throwError "Incomplete degree-necessity import: {degreeNecessityChecked} theorems"
  if checked < 426 then
    throwError "Incomplete proof import: audited only {checked} theorems"
  if segmentChecked < 60 then
    throwError "Incomplete segment import: audited only {segmentChecked} theorems"
  if fourthOrderChecked < 20 then
    throwError "Incomplete fourth-order import: audited only {fourthOrderChecked} theorems"
  if sixthOrderChecked < 100 then
    throwError "Incomplete sixth-order import: audited only {sixthOrderChecked} theorems"
  Lean.logInfo m!"SPR axiom audit passed: {checked} theorems; only \
    propext, Classical.choice, Quot.sound"
  Lean.logInfo m!"Degree-necessity checked declarations: {degreeNecessityChecked}"
  Lean.logInfo m!"Private SPR theorems included: {privateChecked}"
  Lean.logInfo m!"Fourth-order checked declarations: {fourthOrderChecked}; \
    full independent-box synthesis is included"
  Lean.logInfo m!"Sixth-order checked declarations: {sixthOrderChecked}; \
    general sixth-order synthesis is included"
  Lean.logInfo m!"Segment checked declarations: {segmentChecked}; \
    arbitrary-positive-order stable-segment synthesis is included"
  Lean.logInfo m!"Radius bound checked declarations: {radiusBoundChecked}; \
    all-direction synthesis at the closed fraction 100 / 749 is included"
