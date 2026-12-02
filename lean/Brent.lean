import Brent.Paper2.TensorChecks
import Brent.Paper2.RankChecks
import Brent.Paper2.BinaryLift
import Brent.Paper2.Orbit
import Brent.Paper2.RationalUpper
import Brent.Paper2.PolyCertificate
import Brent.Paper2.Boundary
import Brent.Paper2.Spectral.BlockDilation
import Brent.Paper2.Spectral.Riccati
import Brent.Paper2.Spectral.Recovery
import Brent.Paper2.Closure
import Brent.Paper2.PrimeImages
import Brent.Paper2.Integral
import Brent.Paper2.Core
import Brent.Paper2.Main
import Brent.Paper2.Spectral.InvariantGraph
import Brent.Paper2.GraphAlgebra
import Brent.Paper2.Spectral.Projectors
import Brent.Paper2.RelativeClosure
import Brent.Paper2.ActualGraph
import Brent.Paper2.CoefficientClosure
import Brent.Paper2.MarkedGraph
import Brent.Paper2.GraphQuartic
import Brent.Paper2.Graph.DoubleCover
import Brent.Paper2.CoreData.Chart
import Brent.Paper2.Spectral.Marked.Bindings

import Brent.Paper2.Spectral.UnitAnchors
import Brent.Paper2.Spectral.Marked.Recover0
import Brent.Paper2.Spectral.Marked.Recover1

import Brent.Paper2.Spectral.RootPolynomial
import Brent.Paper2.Spectral.Eigenframe

import Brent.Paper2.Spectral.HenselStep
import Brent.Paper2.Spectral.PairedImage

import Brent.Paper2.Spectral.AdicRoot
import Brent.Paper2.Geometry.Specialization

import Brent.Paper2.Spectral.Marked.RootLift0
import Brent.Paper2.Spectral.Marked.RootLift1

import Brent.Paper2.Spectral.Marked.FrameLift0
import Brent.Paper2.Spectral.Marked.FrameLift1

import Brent.Paper2.Residual.Pullback
import Brent.Paper2.Residual.MixedStack

import Brent.Paper2.Residual.Close84
import Brent.Paper2.Graph.RelativeDerivative
import Brent.Paper2.Graph.MarkedBaseJacobian

import Brent.Paper2.Residual.GroupBinding

import Brent.Paper2.Ambient.NormalJacobian
import Brent.Paper2.Ambient.SliceIdeal
import Brent.Paper2.Ambient.TransportODE
import Brent.Paper2.Ambient.RationalCausality
import Brent.Paper2.Graph.RelativeFormalLift
import Brent.Paper2.Geometry.LocalDimensionTransfer

import Brent.Paper2.CoreData.RankAuditRaw
import Brent.Paper2.CoreData.RankAuditCandidate
import Brent.Paper2.Spectral.Marked.Rank0
import Brent.Paper2.Spectral.Marked.Rank1
import Brent.Paper2.Geometry.SchurWitness

import Brent.Paper2.Ambient.MarkedTensorMap

import Brent.Paper2.Ambient.FixedCoreEquations

import Brent.Paper2.Geometry.DPS48FinalComposition

import Brent.Paper2.Orbit.DPS48Lower

import Brent.Paper2.CoreData.AnchoredTangentRank

import Brent.Paper2.Spectral.Marked.PhysicalMinor

import Brent.Paper2.CoreData.RelativeAnchorTarget
import Brent.Paper2.Residual.AugmentedRank
import Brent.Paper2.Spectral.Marked.PhysicalMinorRational

import Brent.Paper2.CoreData.RelativeGrading

import Brent.Paper2.CoreData.RelativeRankNormal

import Brent.Paper2.Spectral.RelativeMoving101
import Brent.Paper2.Spectral.TransferJacobian

import Brent.Paper2.Spectral.RelativeMovingRank101

import Brent.Paper2.Residual.ActualAnchorRank84

import Brent.Paper2.Residual.ActualAnchorVertical

import Brent.Paper2.Nonlinear.SkewProduct
import Brent.Paper2.Nonlinear.DonorInverse
import Brent.Paper2.Nonlinear.RulingEuclid

import Brent.Paper2.Archive.TransportRestore

import Brent.Paper2.Archive.Transport.ActualFlow

import Brent.Paper2.Archive.SectionBinding.Certified

import Brent.Paper2.Archive.NormalizedBaseMap

import Brent.Paper2.Nonlinear.OddRulingRank

import Brent.Paper2.Nonlinear.CrossRank

import Brent.Paper2.Nonlinear.SkewDet
import Brent.Paper2.Nonlinear.RankSpecialization

import Brent.Paper2.Nonlinear.VertexRational

import Brent.Paper2.Nonlinear.OddJetRank

import Brent.Paper2.Nonlinear.RulingDegree
import Brent.Paper2.Nonlinear.CommutatorIdentities

import Brent.Paper2.Nonlinear.PhysicalAnchorBinding

import Brent.Paper2.Nonlinear.Pairing

import Brent.Paper2.Nonlinear.NormalizedPairing
import Brent.Paper2.Nonlinear.AffineReferenceInverse
import Brent.Paper2.Nonlinear.RankWitnessCubic

import Brent.Paper2.Archive.Ambient.Outer

import Brent.Paper2.Archive.Ambient.Embedding

import Brent.Paper2.Archive.Ambient.ResidualSound

import Brent.Paper2.Archive.Ambient.ForwardLift

import Brent.Paper2.Archive.Ambient.CatalogueBinding

import Brent.Paper2.Archive.Ambient.SourceRank
import Brent.Paper2.Archive.Ambient.ProjectedRank

import Brent.Paper2.Archive.Ambient.IntegerRank
import Brent.Paper2.Archive.Ambient.ReverseLift

import Brent.Paper2.Archive.Ambient.NormalComplement

import Brent.Paper2.Archive.Ambient.NormalJets

import Brent.Paper2.Archive.Ambient.FormalElimination

import Brent.Paper2.Archive.Ambient.SourceJets

import Brent.Paper2.Archive.Ambient.SymmetrySourceJet

import Brent.Paper2.Archive.Ambient.CoordinateInverse
import Brent.Paper2.Archive.Ambient.ScaledSymmetryIdeal

import Brent.Paper2.Archive.Ambient.AmbientFormalQuotient

import Brent.Paper2.Archive.QRingTransportFactors

import Brent.Paper2.Archive.QRingResidualTransport

import Brent.Paper2.Archive.ActualOffshellTransport
import Brent.Paper2.Archive.AnchorNormalization

import Brent.Paper2.Archive.SeriesCurry

import Brent.Paper2.Archive.SixthLine.Flow

import Brent.Paper2.Archive.SixthLine.ResidualBinding

import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Nonlinear.EvenBoundaryDet

import Brent.Paper2.Nonlinear.ReceivingMap

import Brent.Paper2.Nonlinear.ReceivingAnchor
import Brent.Paper2.Nonlinear.BoundaryPlane

import Brent.Paper2.Nonlinear.ParityFactors

import Brent.Paper2.Nonlinear.OrderedFactorTheorem

import Brent.Paper2.Nonlinear.CommonGaugeBinding

import Brent.Paper2.Spectral.RiccatiExact
import Brent.Paper2.Residual.QuadricAnchor

import Brent.Paper2.Nonlinear.CubicSourceBinding
import Brent.Paper2.Spectral.RelativeIdeal

import Brent.Paper2.Nonlinear.EtaArchive

import Brent.Paper2.Residual.GraphAnchor
import Brent.Paper2.Geometry.CommonTotalFrame

import Brent.Paper2.Residual.CertifiedInverse

import Brent.Paper2.Nonlinear.RootFreeEven

import Brent.Paper2.Nonlinear.ReceiverRank

import Brent.Paper2.Geometry.ActualReceiverMinor

import Brent.Paper2.Residual.RationalNormal

import Brent.Paper2.Residual.RationalAnchorPhysical

import Brent.Paper2.Residual.ActualRelativeClosure

import Brent.Paper2.Residual.RationalGraphAnchor

import Brent.Paper2.Spectral.GraphOperators
import Brent.Paper2.Spectral.QuadricPlane

import Brent.Paper2.Spectral.JointProjectors
import Brent.Paper2.Spectral.CoefficientDescent

import Brent.Paper2.Spectral.GraphFamilyMembership

import Brent.Paper2.Spectral.TransferFromGraph

import Brent.Paper2.Spectral.ActualGraphAnchor

import Brent.Paper2.Spectral.CanonicalTargetIdentities

import Brent.Paper2.Spectral.ProjectorTransport
import Brent.Paper2.Spectral.JointGraphCoordinates
import Brent.Paper2.Spectral.CanonicalQuadricPlane

import Brent.Paper2.Spectral.GraphComplement
import Brent.Paper2.Spectral.MarkedJointOperators
import Brent.Paper2.Spectral.InvariantProjectors

import Brent.Paper2.Spectral.MarkedGraphSplit
import Brent.Paper2.Spectral.IntertwinerDimension
import Brent.Paper2.Spectral.MarkedProjectorTrace
import Brent.Paper2.Spectral.IntertwinerFormalCoordinates

import Brent.Paper2.Spectral.BlockCoefficientMap
import Brent.Paper2.Spectral.MovingGraphChart
import Brent.Paper2.Spectral.ActualMovingGraph

import Brent.Paper2.Spectral.QuadricOperatorFamily
import Brent.Paper2.Spectral.FormalJointProjectors
import Brent.Paper2.Spectral.FormalSpectralRoots
import Brent.Paper2.Spectral.FormalQuadricGraph
import Brent.Paper2.Spectral.FormalQuadricMark
import Brent.Paper2.Spectral.FormalGraphRecovery
import Brent.Paper2.Residual.PhysicalGroupPullback
import Brent.Paper2.Residual.PhysicalCoefficientMark
import Brent.Paper2.Residual.ClosureFromGraphFamilies

import Brent.Paper2.Spectral.FormalTargetPlane
import Brent.Paper2.Spectral.TargetSpanRebase
import Brent.Paper2.Spectral.LowerCanonicalTarget
import Brent.Paper2.Spectral.TargetSpanDescent
import Brent.Paper2.Spectral.FormalTargetData
import Brent.Paper2.Spectral.FixedTargetFamily
import Brent.Paper2.Spectral.FixedTransferFamily

import Brent.Paper2.Nonlinear.RegularAt
import Brent.Paper2.Residual.RelativePairChart
import Brent.Paper2.Residual.RelativeAugmentedChart
import Brent.Paper2.Residual.RelativePivotHull
import Brent.Paper2.Residual.RelativeTarget

import Brent.Paper2.Residual.RelativeVerticalRank
import Brent.Paper2.Residual.RelativeDivisor
import Brent.Paper2.Residual.RelativeSourceRank
import Brent.Paper2.Residual.RelativeParameter
import Brent.Paper2.Residual.RelativeNormal
import Brent.Paper2.Residual.RelativeReferenceLift
import Brent.Paper2.Residual.RelativePhysicalError
import Brent.Paper2.Residual.RelativeActualTensor
import Brent.Paper2.Residual.RelativeGraphClosure
import Brent.Paper2.Residual.RelativeActualPair
import Brent.Paper2.Residual.RelativeAggregateRegular
import Brent.Paper2.Residual.RelativeAlternateReferences
import Brent.Paper2.Residual.RelativeCenteredPair
import Brent.Paper2.Residual.RelativeChartAssembly
import Brent.Paper2.Residual.RelativeCommuteTransport
import Brent.Paper2.Residual.RelativeFrame
import Brent.Paper2.Residual.RelativeFrameAt
import Brent.Paper2.Residual.RelativeGraphSource
import Brent.Paper2.Residual.RelativeMovingChart
import Brent.Paper2.Residual.RelativeMovingFamily
import Brent.Paper2.Residual.RelativeMovingFrames
import Brent.Paper2.Residual.RelativeMovingRegular
import Brent.Paper2.Residual.RelativeReceivingRoot
import Brent.Paper2.Residual.RelativeSourceSections
import Brent.Paper2.Residual.RelativeSourceSubstitution
import Brent.Paper2.Residual.RelativeSpectralAmbient
import Brent.Paper2.Residual.RelativeSpectralCoordinates
import Brent.Paper2.Residual.RelativeTransport
import Brent.Paper2.Spectral.CanonicalMovingGraph
import Brent.Paper2.Spectral.MovingTargetFunctor
import Brent.Paper2.Spectral.VaryingGraphRecovery
import Brent.Paper2.Spectral.VaryingTransferRecovery
import Brent.Paper2.Residual.RelativeTargetBinding
import Brent.Paper2.Residual.RelativeSourceJets
import Brent.Paper2.Residual.ActualGroupFrames
import Brent.Paper2.Residual.ActualAlternateMarks
import Brent.Paper2.Residual.ActualMovingJets
import Brent.Paper2.Residual.ActualMovingFrameMark
import Brent.Paper2.Residual.ActualGroupReferences
import Brent.Paper2.Residual.ActualGroupData
import Brent.Paper2.Residual.ActualAggregateCommutation
import Brent.Paper2.Residual.ActualGroupGrading
import Brent.Paper2.Residual.ActualTargetBinding
import Brent.Paper2.Residual.ActualTargetPencils
import Brent.Paper2.Geometry.AnchoredRecovery
import Brent.Paper2.Geometry.MarkedLocalPullback
import Brent.Paper2.Geometry.OrderedFamilyComposition
import Brent.Paper2.Geometry.LocalImageComposition
import Brent.Paper2.Geometry.RationalClosedPoint
import Brent.Paper2.Geometry.AffinePrimeImage
import Brent.Paper2.Geometry.AbsoluteAggregates
import Brent.Paper2.Geometry.OrderedEtaleCover
import Brent.Paper2.Geometry.LocalSpectralRecovery
import Brent.Paper2.Geometry.CoreAggregatePullback
import Brent.Paper2.Geometry.MarkedDimensionComparison
import Brent.Paper2.Geometry.CatalogueFormalComparison
import Brent.Paper2.Geometry.AbsoluteGraphDescent
import Brent.Paper2.Geometry.AbsoluteRawDescent
import Brent.Paper2.Geometry.AbsoluteTransverseImage
import Brent.Paper2.Geometry.GaugeSignAudit
import Brent.Paper2.Geometry.AbsoluteBoundary
import Brent.Paper2.Geometry.AbsoluteSourceBinding
import Brent.Paper2.Geometry.AbsoluteDivisorBinding
import Brent.Paper2.Geometry.AbsoluteDivisorSpecialization
import Brent.Paper2.Geometry.AbsoluteRankSeparation
import Brent.Paper2.Archive.Ambient.CatalogueGauge
import Brent.Paper2.Residual.RelativeEvenDerivative
import Brent.Paper2.Residual.RelativeFixedFrame
import Brent.Paper2.Residual.RelativeFixedGraphJets
import Brent.Paper2.Residual.RelativeFixedRuling
import Brent.Paper2.Residual.RelativeJetArithmetic
import Brent.Paper2.Residual.RelativeVerticalFirstRow
import Brent.Paper2.Nonlinear.ActualAffineInverse
import Brent.Paper2.Nonlinear.ActualCubic
import Brent.Paper2.Nonlinear.ActualDonorCompatibility
import Brent.Paper2.Nonlinear.ActualNumerators
import Brent.Paper2.Nonlinear.Compatibility
import Brent.Paper2.Nonlinear.CrossCoefficient
import Brent.Paper2.Nonlinear.CubicBalance
import Brent.Paper2.Nonlinear.CubicReduction
import Brent.Paper2.Nonlinear.DonorAlgebra
import Brent.Paper2.Nonlinear.DonorCompatibility
import Brent.Paper2.Nonlinear.DonorPolynomial
import Brent.Paper2.Nonlinear.GraphReflection
import Brent.Paper2.Nonlinear.ModularRegularAt
import Brent.Paper2.Nonlinear.OddJetCoefficient
import Brent.Paper2.Nonlinear.OddRulingCoefficient
import Brent.Paper2.Nonlinear.PhysicalReference
import Brent.Paper2.Nonlinear.SampleTransversality
import Brent.Paper2.Nonlinear.SourceAffineBinding
import Brent.Paper2.Nonlinear.SourceAlternating
import Brent.Paper2.Nonlinear.SourceEvenDet
import Brent.Paper2.Nonlinear.SourceReceiverBaseline
import Brent.Paper2.Nonlinear.SourceResolvent
import Brent.Paper2.Nonlinear.TransportDonor
import Brent.Paper2.Geometry.AbsoluteParameterDominance
import Brent.Paper2.Geometry.CatalogueSparseEquiv
import Brent.Paper2.Nonlinear.CubicIrreducibilityWitness
import Brent.Paper2.Residual.AlternateFrameIntegration

import Brent.Paper2.Nonlinear.ActualDonorDivision
import Brent.Paper2.Nonlinear.ActualDonorUnits
import Brent.Paper2.Nonlinear.DonorDivisionActualCoefficients
import Brent.Paper2.Nonlinear.DonorDivisionBoundary
import Brent.Paper2.Nonlinear.DonorDivisionBoundaryA
import Brent.Paper2.Nonlinear.DonorDivisionDescent
import Brent.Paper2.Nonlinear.DonorDivisionPolynomial
import Brent.Paper2.Nonlinear.DonorDivisionWords
import Brent.Paper2.Nonlinear.EtaDivisionData
import Brent.Paper2.Nonlinear.DonorWordSpan
import Brent.Paper2.Residual.ActualAlternateTargets
import Brent.Paper2.Residual.ActualCanonicalAlgebra
import Brent.Paper2.Residual.ActualDonorWordSpan
import Brent.Paper2.Residual.ActualPhysicalClosure
import Brent.Paper2.Residual.ActualReflectedTarget
import Brent.Paper2.Residual.ActualTargetAlgebra
import Brent.Paper2.Residual.ActualTargetSpanDescent
import Brent.Paper2.Residual.ActualTargetWordAlgebra
import Brent.Paper2.Geometry.AbsoluteBaseDifferential
import Brent.Paper2.Geometry.AbsoluteComponentBoundary
import Brent.Paper2.Geometry.AbsoluteImageDimension
import Brent.Paper2.Geometry.AbsoluteMarkedSpectra
import Brent.Paper2.Geometry.AbsoluteVerticalDifferential
import Brent.Paper2.Geometry.GenericBoundaryArc
import Brent.Paper2.Geometry.GenericBoundarySpecialization
import Brent.Paper2.Geometry.GenericCompatibleComponent
import Brent.Paper2.Geometry.GenericCubicLocal
import Brent.Paper2.Geometry.GenericReceivingNaturality
import Brent.Paper2.Geometry.GenericZeroSection
import Brent.Paper2.Nonlinear.ReceivingZeroSection
import Brent.Paper2.Nonlinear.RegularOver

import Brent.Paper2.Residual.ActualOddElimination

import Brent.Paper2.Residual.ActualReceiverAffine

import Brent.Paper2.Residual.ActualReceiverRemainder

import Brent.Paper2.Residual.ActualReceiverBlockCertificate

import Brent.Paper2.Geometry.AbsoluteJointCover
import Brent.Paper2.Geometry.AbsolutePencilCommutation
import Brent.Paper2.Geometry.AbsoluteOrderedRecovery
import Brent.Paper2.Geometry.AbsoluteAnchoredFactors
import Brent.Paper2.Geometry.AbsoluteCoreRecovery

import Brent.Paper2.Geometry.AbsoluteCommonCover
import Brent.Paper2.Geometry.AbsoluteTotalRegular
import Brent.Paper2.Geometry.AbsoluteRawTotal
import Brent.Paper2.Geometry.AbsoluteCommonTotal

import Brent.Paper2.Nonlinear.GraphTangentClosed
import Brent.Paper2.Geometry.AbsoluteRecoveredFactors
import Brent.Paper2.Geometry.AbsolutePencilBinding
import Brent.Paper2.Geometry.AbsoluteFullTotal
import Brent.Paper2.Residual.ActualRulingClosed
import Brent.Paper2.Geometry.ActualJacobianKernelData
import Brent.Paper2.Geometry.ActualJacobianRank
import Brent.Paper2.Geometry.MarkedCoreFrameBridge

import Brent.Paper2.Geometry.MovingCoreFrameAnchors
import Brent.Paper2.Geometry.ActualCoreDimension
import Brent.Paper2.Residual.ActualReceiverCyclic
import Brent.Paper2.Residual.ActualRulingBinding
import Brent.Paper2.Residual.RulingSquareReconciliation

import Brent.Paper2.Geometry.MovingCoreFrameData
import Brent.Paper2.Geometry.MovingCoreFrameCleared
import Brent.Paper2.Geometry.MovingCoreFrameChecks
import Brent.Paper2.Geometry.MovingCoreFrameAlgebra
import Brent.Paper2.Geometry.PolynomialAdicTransfer
import Brent.Paper2.Geometry.MovingCoreBase
import Brent.Paper2.Geometry.MovingCoreNormalization
import Brent.Paper2.Geometry.MovingCoreSlice
import Brent.Paper2.Geometry.MovingCoreSliceInverse
import Brent.Paper2.Geometry.MovingCoreDimensionTransfer
import Brent.Paper2.Residual.ActualFirstJet

import Brent.Paper2.Nonlinear.PolynomialRankTransfer

import Brent.Paper2.Nonlinear.CrossPolynomialOperator

import Brent.Paper2.Nonlinear.CrossProjectorBinding

import Brent.Paper2.Nonlinear.ActualDonorCancellation

import Brent.Paper2.Nonlinear.ActualOddRulingDegree
import Brent.Paper2.Nonlinear.ActualOddInfinity
import Brent.Paper2.Residual.ActualReceiverFinalComposition
import Brent.Paper2.Nonlinear.ActualFiniteBoundaryClosure
import Brent.Paper2.Nonlinear.ActualOddJetTransport
import Brent.Paper2.Nonlinear.BoundaryCentralizerRank
import Brent.Paper2.Nonlinear.BoundaryQuadraticRankTransfer
import Brent.Paper2.Nonlinear.Worker01
import Brent.Paper2.Nonlinear.Worker03
import Brent.Paper2.Nonlinear.Worker04
import Brent.Paper2.Nonlinear.Worker06
import Brent.Paper2.Nonlinear.Worker08
import Brent.Paper2.Nonlinear.Worker09
import Brent.Paper2.Nonlinear.Worker10
import Brent.Paper2.Nonlinear.Worker11
import Brent.Paper2.Nonlinear.Worker12
import Brent.Paper2.Nonlinear.Worker14
import Brent.Paper2.Nonlinear.Worker15
import Brent.Paper2.Nonlinear.Worker16
import Brent.Paper2.Nonlinear.Worker17
import Brent.Paper2.Nonlinear.ActualPureCubic
import Brent.Paper2.Nonlinear.Worker19
import Brent.Paper2.Nonlinear.ActualMixedCubic
import Brent.Paper2.Nonlinear.FixedRulingPolarization
import Brent.Paper2.Nonlinear.ActualCubicClosure
import Brent.Paper2.Nonlinear.ActualCrossReduction
import Brent.Paper2.Nonlinear.ActualCrossQuotient
import Brent.Paper2.Nonlinear.CrossSpectralPencil
import Brent.Paper2.Nonlinear.ActualCrossSpectralRows
import Brent.Paper2.Nonlinear.Worker24
import Brent.Paper2.Nonlinear.ActualSpectralTrace
import Brent.Paper2.Nonlinear.ActualSpectralReferenceDet
import Brent.Paper2.Nonlinear.SpectralCofactorBilinear
import Brent.Paper2.Nonlinear.SpectralCofactorSource
import Brent.Paper2.Nonlinear.SpectralCofactorTraceBinding
import Brent.Paper2.Nonlinear.WeightedSpectralQuartic
import Brent.Paper2.Nonlinear.WeightedCrossProjector
import Brent.Paper2.Nonlinear.WeightedCrossRank
import Brent.Paper2.Nonlinear.MappedActualCubic
import Brent.Paper2.Nonlinear.ActualWeightedSpectral
import Brent.Paper2.Nonlinear.SpectralGauge
import Brent.Paper2.Nonlinear.CrossBoundaryAxis
import Brent.Paper2.Nonlinear.CrossBoundaryRootJet
import Brent.Paper2.Nonlinear.RankSource
import Brent.Paper2.Nonlinear.RankPhysical
import Brent.Paper2.Nonlinear.RankReference
import Brent.Paper2.Nonlinear.OddJetClearing
import Brent.Paper2.Nonlinear.OddJetDonor
import Brent.Paper2.Nonlinear.FinalBoundary
import Brent.Paper2.Nonlinear.FinalBoundaryTransfer
import Brent.Paper2.Nonlinear.ActualWeightedCrossKernel
import Brent.Paper2.Nonlinear.ActualGenericCrossClosure
import Brent.Paper2.Nonlinear.ActualGenericCrossRows
import Brent.Paper2.Nonlinear.SpectralCofactor
import Brent.Paper2.Nonlinear.SpectralComplement
import Brent.Paper2.Nonlinear.SpectralDescent
import Brent.Paper2.Nonlinear.SpectralDet
import Brent.Paper2.Nonlinear.SpectralRows
import Brent.Paper2.Nonlinear.SpectralTrace
import Brent.Paper2.Nonlinear.CrossBoundaryClearing
import Brent.Paper2.Nonlinear.CrossBoundaryCoefficientJet
import Brent.Paper2.Nonlinear.CrossBoundaryOperator
import Brent.Paper2.Nonlinear.CrossBoundaryPhysicalJet
import Brent.Paper2.Nonlinear.CrossBoundaryRows
import Brent.Paper2.Nonlinear.RankCoefficient
import Brent.Paper2.Nonlinear.RankGraph
import Brent.Paper2.Nonlinear.OddJetAxisBinding
import Brent.Paper2.Nonlinear.OddJetCoefficients
import Brent.Paper2.Nonlinear.OddJetPhysical
import Brent.Paper2.Nonlinear.OddJetSlotBinding
import Brent.Paper2.Nonlinear.FinalBoundaryUnits
import Brent.Paper2.Nonlinear.FinalInterior
import Brent.Paper2.Nonlinear.FinalOddRows
import Brent.Paper2.Nonlinear.FinalProportional
import Brent.Paper2.Nonlinear.FinalRemainder
import Brent.Paper2.Nonlinear.OddRankActual
import Brent.Paper2.Nonlinear.OddRankBoundary
import Brent.Paper2.Nonlinear.OddRankBoundaryUnits
import Brent.Paper2.Nonlinear.OddRankCentralizer
import Brent.Paper2.Nonlinear.OddRankDonorUnits
import Brent.Paper2.Nonlinear.OddRankElimination
import Brent.Paper2.Nonlinear.OddRankExtension
import Brent.Paper2.Nonlinear.OddRankInterfaces
import Brent.Paper2.Nonlinear.OddRankMixing
import Brent.Paper2.Nonlinear.OddRankPhysical
import Brent.Paper2.Nonlinear.OddRankPolynomial
import Brent.Paper2.Nonlinear.OddRankReference
import Brent.Paper2.Nonlinear.OddRankSource
import Brent.Paper2.Nonlinear.OddRankWitness
import Brent.Paper2.Nonlinear.GraphRankBoundary
import Brent.Paper2.Nonlinear.GraphRankCross
import Brent.Paper2.Nonlinear.GraphRankElimination
import Brent.Paper2.Nonlinear.GraphRankJet
import Brent.Paper2.Nonlinear.GraphRankLocal
import Brent.Paper2.Nonlinear.GraphRankOdd
import Brent.Paper2.Nonlinear.GraphRankOddOperator
import Brent.Paper2.Nonlinear.GraphRankPhysical
import Brent.Paper2.Nonlinear.OddInterior
import Brent.Paper2.Nonlinear.OddInteriorAlgebra
import Brent.Paper2.Nonlinear.OddInteriorGraph
import Brent.Paper2.Nonlinear.OddInteriorGraphBinding
import Brent.Paper2.Nonlinear.OddInteriorGraphPolynomial
import Brent.Paper2.Nonlinear.OddInteriorJet
import Brent.Paper2.Nonlinear.OddInteriorPacking
import Brent.Paper2.Nonlinear.OddInteriorPhysical
import Brent.Paper2.Nonlinear.OddInteriorRows
import Brent.Paper2.Nonlinear.MarkedDescentChart
import Brent.Paper2.Nonlinear.MarkedDescentField
import Brent.Paper2.Nonlinear.MarkedDescentFinal
import Brent.Paper2.Nonlinear.MarkedDescentIndependence
import Brent.Paper2.Nonlinear.MarkedDescentNaturality
import Brent.Paper2.Nonlinear.MarkedDescentPencils
import Brent.Paper2.Nonlinear.MarkedDescentRoots
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsCubic
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsEta
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsGraph
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsGraphPivot
import Brent.Paper2.Nonlinear.CrossComplementAxisBinding
import Brent.Paper2.Nonlinear.CrossComplementCompound
import Brent.Paper2.Nonlinear.CrossComplementDonor
import Brent.Paper2.Nonlinear.CrossComplementGaugeAlgebra
import Brent.Paper2.Nonlinear.CrossComplementJet
import Brent.Paper2.Nonlinear.CrossComplementNormalization
import Brent.Paper2.Nonlinear.CrossComplementPhysical
import Brent.Paper2.Nonlinear.CrossComplementPolynomial
import Brent.Paper2.Nonlinear.CrossComplementReferenceGauge
import Brent.Paper2.Nonlinear.GraphClosureEvenJet
import Brent.Paper2.Nonlinear.GraphClosureOddJet
import Brent.Paper2.Nonlinear.GraphClosurePhysicalJet
import Brent.Paper2.Nonlinear.CrossCommonPivotSwap
import Brent.Paper2.Nonlinear.GenericCrossRank128

import Brent.Paper2.Nonlinear.MarkedReceivingFrontier
import Brent.Paper2.Nonlinear.AffineReceivingNormalization
import Brent.Paper2.Nonlinear.RegularMatrixTransport
import Brent.Paper2.Nonlinear.MovingRootPhysicalTransport
import Brent.Paper2.Nonlinear.ActualAffineReceivingNormalization
import Brent.Paper2.Nonlinear.ActualSparseSourceInverse
import Brent.Paper2.Nonlinear.QuarticQuadraticRemainder
import Brent.Paper2.Nonlinear.RulingCharacteristicIdentity
import Brent.Paper2.Nonlinear.ActualRulingCharacteristicIdentity
import Brent.Paper2.Nonlinear.OddReferenceCorrectionAlgebra
import Brent.Paper2.Nonlinear.ActualOddDonorCorrection
import Brent.Paper2.Nonlinear.GraphPhysicalFirstJet
import Brent.Paper2.Nonlinear.RegularMatrixJetTransport
import Brent.Paper2.Nonlinear.MovingCrossMixedDegree
import Brent.Paper2.Nonlinear.MovingCubicIdentity
import Brent.Paper2.Nonlinear.RegularPolynomialTransport
import Brent.Paper2.Nonlinear.RegularReferenceSandwich
import Brent.Paper2.Nonlinear.MovingArchiveAxisTransport
import Brent.Paper2.Nonlinear.PhysicalResolventPolynomial
import Brent.Paper2.Residual.ActualOddReferenceCyclicity
import Brent.Paper2.Nonlinear.OddReferenceCorrection
import Brent.Paper2.Nonlinear.PhysicalParityInvolution
import Brent.Paper2.Nonlinear.ParityBoundaryCoefficients
import Brent.Paper2.Nonlinear.RegularFractionTransport
import Brent.Paper2.Nonlinear.MatrixFractionTransport
import Brent.Paper2.Nonlinear.UnitReferenceCommutation
import Brent.Paper2.Nonlinear.GraphMarkedCrossClosure
import Brent.Paper2.Nonlinear.ParityGraphFrames
import Brent.Paper2.Nonlinear.GraphParityInvolution
import Brent.Paper2.Nonlinear.ParityGaugeAlgebra
import Brent.Paper2.Nonlinear.PfaffianInsertionWords
import Brent.Paper2.Nonlinear.PoleDonorCancellation
import Brent.Paper2.Nonlinear.OddReceivingParameterTransport
import Brent.Paper2.Nonlinear.ActualOddReceivingParameters
import Brent.Paper2.Nonlinear.ActualGraphDerivativeClosure
import Brent.Paper2.Nonlinear.ActualGraphCrossClosure
import Brent.Paper2.Nonlinear.ActualOddMixingTransport
import Brent.Paper2.Nonlinear.GraphDiagonalOdd
import Brent.Paper2.Nonlinear.OddReferenceMarkedClosure
import Brent.Paper2.Nonlinear.AlternatingPairingDiagonal
import Brent.Paper2.Nonlinear.PhysicalParitySourceTransport
import Brent.Paper2.Nonlinear.ActualParityReceivingCoefficients
import Brent.Paper2.Nonlinear.GraphReducedOddDiagonal
import Brent.Paper2.Nonlinear.SourceParityInvolution
import Brent.Paper2.Nonlinear.SourceParityMatrix
import Brent.Paper2.Nonlinear.ParityEtaCoefficients
import Brent.Paper2.Nonlinear.WeightedReferenceUnitTransport
import Brent.Paper2.Nonlinear.NormalizedOddJetMatrices
import Brent.Paper2.Nonlinear.PfaffianReferenceJetTransport
import Brent.Paper2.Nonlinear.MovingDiagonalOdd
import Brent.Paper2.Nonlinear.SourceEvenSpectrum
import Brent.Paper2.Nonlinear.SourceDiagonalPlane
import Brent.Paper2.Nonlinear.ParityCorrectionInvolution
import Brent.Paper2.Nonlinear.EtaPolynomialFactorization
import Brent.Paper2.Nonlinear.GraphParityScalar
import Brent.Paper2.Nonlinear.TangentPolynomialCertificate
import Brent.Paper2.Nonlinear.ActualMovingOddBoundary
import Brent.Paper2.Nonlinear.ActualOddInfinityJet
import Brent.Paper2.Nonlinear.MovingCubicRulingRows
import Brent.Paper2.Nonlinear.ActualGraphOddClosure
import Brent.Paper2.Nonlinear.ActualMarkedOddClosure
import Brent.Paper2.DPS48Closure
import Brent.Paper2.Nonlinear.GraphOddClosure
import Brent.Paper2.Nonlinear.GraphParityMatrices
import Brent.Paper2.Nonlinear.GraphParityPhysicalMatrices
import Brent.Paper2.Nonlinear.ActualParityGraphOpen
import Brent.Paper2.Nonlinear.ActualParityEtaTransport
import Brent.Paper2.Nonlinear.MatrixCubicBezoutian
import Brent.Paper2.Nonlinear.RulingTangentRemainder
import Brent.Paper2.Nonlinear.SourceTangentAtZero
import Brent.Paper2.Nonlinear.SourceBoundaryReciprocity
import Brent.Paper2.Nonlinear.TangentBezoutCertificate
import Brent.Paper2.Nonlinear.TangentRemainderEvaluation
import Brent.Paper2.Nonlinear.SourceTangentBoundaryNormalization
import Brent.Paper2.Nonlinear.SourceTangentAdjugateWords
import Brent.Paper2.Nonlinear.SourceTangentAtInfinity
import Brent.Paper2.Nonlinear.SourceTangentGraphFactors
import Brent.Paper2.Nonlinear.SourceTangentWeightedData
import Brent.Paper2.Nonlinear.SourceTangentInfinityGraph
import Brent.Paper2.Nonlinear.SourceTangentRemainder
import Brent.Paper2.Nonlinear.PfaffianPencilCoefficients
import Brent.Paper2.Nonlinear.SourcePairingContractions
import Brent.Paper2.Nonlinear.SourceTangentPairingRows
import Brent.Paper2.Nonlinear.SourceTangentBoundaryWedgeData
import Brent.Paper2.Nonlinear.SourceTangentWeightedSymmetry
import Brent.Paper2.Nonlinear.CofactorPencilEntries
import Brent.Paper2.Nonlinear.SourceTangentPencilAdjugates
import Brent.Paper2.Nonlinear.SourceTangentPencilWords
