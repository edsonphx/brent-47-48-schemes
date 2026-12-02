import SourceAdjugateFrameAudit
import ReducedEvenPencilFactorizationAudit
import ReceivingAdjugateFrameAudit
import PairedPencilFactorizationAudit
import AdjugatePencilTranslationAudit
import PfaffianCongruenceAudit
import GaussianInverseUniquenessAudit
import BorderedMatrixNonzeroAudit
import FiniteMatrixBorderAudit
import PhysicalCoefficientRegularityAudit
import ReceivingGaugeAnchorAudit
import ReceivingPencilAnchorAudit
import RelativeGraphSourceCoreAudit
import RelativeSourceCoordinatesAudit
import ActualAnchorAugmentedBorderAudit
import ActualAnchorDerivativeEntriesAudit
import ActualAnchorNaturalEntryTransportAudit
import ActualAnchorNaturalMinorAssemblyAudit
import ActualAnchorPhysicalEntryBindingAudit
import ActualAnchorPowerTableBindingAudit
import ActualAnchorSliceBindingAudit
import ActualAnchorWitnessBorderBindingAudit
import ActualAnchorWitnessProductAudit
import ActualAnchorPhysicalAudit
import FormalReceivingNormalizationAudit
import ReceivingNormalizationCertificateAudit
import CubicAdjugatePolarizationAudit
import PolynomialMatrixExtensionAudit
import QuinticCofactorPencilAudit
import QuinticCoefficientSamplingAudit
import QuarticQuadraticRemainderAudit
import QuadraticRemainderUnitsAudit
import Brent
import MatrixQuadraticResolventAudit
import ActualAnchorSchurComplementAudit
import GraphCommutatorAxiomAudit
import ResidualClosureAxiomAudit
import SpectralDescentAxiomAudit
import FormalDimensionRankAxiomAudit
import FormalSliceGeometryAxiomAudit
import ResidualOperatorAxiomAudit
import SpectralGraphReductionAxiomAudit
import InverseFactorCancellationAudit
import SpectralGraphOperatorsAudit
import ParityBlockAssemblyAudit
import RationalClosedPointAudit
import RegularMatrixJetTransportAudit
import RegularPolynomialTransportAudit
import RegularReferenceSandwichAudit
import SpectralSimpleRootProjectorsAudit
import SpectralTransferFromGraphAudit
import AffineReferenceInverseAudit
import GeometricPullbackAudit
import GraphClosureFoundationsAudit
import OddGraphJetRowsAudit
import SparseAlternatingInverseAudit
import OrderedEigenframeAudit
import OrderedJacobianAudit
import EvenPencilFrameAudit
import HomogeneousGraphParityAudit
import MatrixPencilSpectralTransferAudit
import GaussianEliminationBlocksAudit
import GaussianEliminationCompatibilityAudit
import GaussianEliminationInvariantAudit
import GaussianEliminationMatrixStepAudit
import GaussianEliminationPreparationAudit
import GaussianEliminationRowEntriesAudit
import GaussianEliminationRowsAudit
import GaussianEliminationShapeAudit
import GaussianEliminationStagesAudit
import GaussianInputOutputRowsAudit
import GaussianInverseCorrectnessAudit
import GaussianPivotAudit
import GaussianPivotNormalizationAudit
import InverseReplayKernelAudit
import MatrixRowOperationsAudit
import RelativeMovingRegularAudit
import RelativeReceivingRootAudit
import PackedNaturalDotAudit
import GraphDenominatorUnitsAudit
import GraphReferenceUnitsAudit
import PhysicalGraphGaugeAudit
import GraphFrameDeterminantsAudit
import FrameContractionAudit
import AdjugatePencilCoefficientsAudit
import AdjugatePencilGaugeAudit
import Lean.Util.CollectAxioms
import RulingGraphNumeratorAudit
import RulingMatrixUnitsAudit
import RulingGraphAlgebraAudit
import RulingGraphDirectionAudit
import GraphIntertwinerFoundationsAudit
import PhysicalAnchorBindingAudit
import RootFreeEvenAudit

/-! Transitive trust and production naming gates for imported Brent declarations.

The module-based selection includes private declarations and generated helpers.
This command checks the kernel environment; it does not create mathematical
axioms or replace any proof. Run it with the pinned Lean toolchain after building
the Brent library.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let obsoleteMarkers := ["agent", "coordinator"]
  let numberedWorker (name : Name) : Bool :=
    ((name.toString.toLower.splitOn "worker").drop 1).any fun suffix =>
      match suffix.toList with
      | c :: _ => c.isDigit
      | [] => false
  let modules := env.header.moduleNames.filter (fun name => name.getRoot == `Brent)
  for moduleName in modules do
    if numberedWorker moduleName then
      throwError "Obsolete development identifier in module {moduleName}"
    for marker in obsoleteMarkers do
      if (moduleName.toString.toLower.splitOn marker).length > 1 then
        throwError "Obsolete development identifier in module {moduleName}"
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some index =>
      if (env.header.moduleNames[index]!).getRoot == `Brent then
        names.push name
      else
        names
    | none => names
  if declarations.isEmpty then
    throwError "No Brent declarations were found for the trust audit"
  -- The imported environment is fixed, so each dependency need only be visited once.
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    if numberedWorker declaration then
      throwError "Obsolete development identifier in declaration {declaration}"
    for marker in obsoleteMarkers do
      if (declaration.toString.toLower.splitOn marker).length > 1 then
        throwError "Obsolete development identifier in declaration {declaration}"
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Brent axiom and naming audit passed for {declarations.size} declarations in {modules.size} Brent modules."
import CyclicAlternatingFormsAudit
import CyclicBasisTransportAudit
import QuadraticTangentReductionAudit
import TracefreeQuadraticDivisionAudit
