import Lake
open Lake DSL

/- Run with: elan run leanprover/lean4:v4.29.1 lake build. -/
package brent where
  version := v!"0.1.0"
  moreLeanArgs := #["-s", "65536"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "5e932f97dd25535344f80f9dd8da3aab83df0fe6"

@[default_target]
lean_lib Brent

lean_lib GraphCommutatorAxiomAudit
lean_lib ResidualClosureAxiomAudit
lean_lib SpectralDescentAxiomAudit

lean_lib FormalDimensionRankAxiomAudit
lean_lib FormalSliceGeometryAxiomAudit
lean_lib ResidualOperatorAxiomAudit
lean_lib SpectralGraphReductionAxiomAudit

lean_lib InverseFactorCancellationAudit
lean_lib SpectralGraphOperatorsAudit

lean_lib ParityBlockAssemblyAudit
lean_lib RationalClosedPointAudit
lean_lib RegularMatrixJetTransportAudit
lean_lib RegularPolynomialTransportAudit
lean_lib RegularReferenceSandwichAudit
lean_lib SpectralSimpleRootProjectorsAudit
lean_lib SpectralTransferFromGraphAudit

lean_lib AffineReferenceInverseAudit
lean_lib GeometricPullbackAudit
lean_lib GraphClosureFoundationsAudit
lean_lib OddGraphJetRowsAudit
lean_lib SparseAlternatingInverseAudit

lean_lib OrderedEigenframeAudit
lean_lib OrderedJacobianAudit
lean_lib MatrixPencilSpectralTransferAudit

@[default_target]
lean_lib GraphCoordinateAxiomAudit

@[default_target]
lean_lib FormalCoordinateFoundationsAudit

@[default_target]
lean_lib LocalGeometryFoundationsAxiomAudit

@[default_target]
lean_lib GraphIntertwinerFoundationsAudit

@[default_target]
lean_lib PhysicalAnchorBindingAudit

@[default_target]
lean_lib RootFreeEvenAudit

@[default_target]
lean_lib GermFamilyAudit

@[default_target]
lean_lib BrentAxiomAudit

lean_lib MatrixQuadraticResolventAudit

@[default_target]
lean_lib OriginalFrameDataAudit

@[default_target]
lean_lib PrimeImageSuccessorDimensionAudit

@[default_target]
lean_lib LeftLinearRecurrenceAudit

@[default_target]
lean_lib IdentityPrefixPivotAudit

@[default_target]
lean_lib BorderedMatrixAudit

@[default_target]
lean_lib GaussianEliminationBlocksAudit

@[default_target]
lean_lib GaussianEliminationCompatibilityAudit

@[default_target]
lean_lib GaussianEliminationInvariantAudit

@[default_target]
lean_lib GaussianEliminationMatrixStepAudit

@[default_target]
lean_lib GaussianEliminationPreparationAudit

@[default_target]
lean_lib GaussianEliminationRowEntriesAudit

@[default_target]
lean_lib GaussianEliminationRowsAudit

@[default_target]
lean_lib GaussianEliminationShapeAudit

@[default_target]
lean_lib GaussianEliminationStagesAudit

@[default_target]
lean_lib GaussianInputOutputRowsAudit

@[default_target]
lean_lib GaussianInverseCorrectnessAudit

@[default_target]
lean_lib GaussianPivotAudit

@[default_target]
lean_lib GaussianPivotNormalizationAudit

@[default_target]
lean_lib InverseReplayKernelAudit

@[default_target]
lean_lib MatrixRowOperationsAudit

@[default_target]
lean_lib RelativeMovingRegularAudit

@[default_target]
lean_lib RelativeReceivingRootAudit

@[default_target]
lean_lib PackedNaturalDotAudit

@[default_target]
lean_lib GraphDenominatorUnitsAudit

@[default_target]
lean_lib GraphReferenceUnitsAudit

@[default_target]
lean_lib PhysicalGraphGaugeAudit

@[default_target]
lean_lib GraphFrameDeterminantsAudit

@[default_target]
lean_lib FrameContractionAudit

@[default_target]
lean_lib AdjugatePencilCoefficientsAudit

@[default_target]
lean_lib AdjugatePencilGaugeAudit

@[default_target]
lean_lib RulingGraphNumeratorAudit

@[default_target]
lean_lib RulingMatrixUnitsAudit

@[default_target]
lean_lib RulingGraphAlgebraAudit

@[default_target]
lean_lib RulingGraphDirectionAudit

@[default_target]
lean_lib AdjugateCoefficientTraceAudit

@[default_target]
lean_lib AdjugateCubicPolarizationAudit

@[default_target]
lean_lib AdjugatePencilTranslationAudit

@[default_target]
lean_lib EvenPencilFrameAudit

@[default_target]
lean_lib MatrixAdjugateCoefficientTransferAudit

@[default_target]
lean_lib PairedPencilAlternatingTransferAudit

@[default_target]
lean_lib PairedPencilFactorizationAudit

@[default_target]
lean_lib PfaffianAdjugateIdentityAudit

@[default_target]
lean_lib PhysicalPencilAlternatingTransferAudit

@[default_target]
lean_lib ReceivingAdjugateFrameAudit

@[default_target]
lean_lib ReceivingCofactorFrameAudit

@[default_target]
lean_lib ReceivingCofactorGraphDataAudit

@[default_target]
lean_lib ReceivingCofactorLeadingSamplesAudit

@[default_target]
lean_lib ReceivingCofactorMixedLinearSamplesAudit

@[default_target]
lean_lib ReceivingCofactorMixedQuadraticSamplesAudit

@[default_target]
lean_lib ReceivingCofactorProportionalityAudit

@[default_target]
lean_lib ReceivingCofactorSourceExpansionAudit

@[default_target]
lean_lib ReceivingCofactorSourcePatternAudit

@[default_target]
lean_lib ReceivingCofactorSourcePolynomialAudit

@[default_target]
lean_lib ReducedEvenPencilFactorizationAudit

@[default_target]
lean_lib RulingSourceSquareDataAudit

@[default_target]
lean_lib SourceAdjugateFrameAudit

@[default_target]
lean_lib SourceCofactorPatternAudit

@[default_target]
lean_lib SourceCofactorPolarizationAudit

@[default_target]
lean_lib SourceParityInterpolationAudit

@[default_target]
lean_lib SparseExpressionAudit

@[default_target]
lean_lib SpectralCofactorDataAudit

@[default_target]
lean_lib SpectralCofactorFrameBindingAudit

@[default_target]
lean_lib SpectralCofactorUnitRelationsAudit

@[default_target]
lean_lib StructuralMergeSortAudit
