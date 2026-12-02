import Brent.Paper2.PrimeImages
import Brent.Paper2.Geometry.RationalMark
import Brent.Paper2.Geometry.OrderedEtaleCover
import Brent.Paper2.Geometry.AffinePrimeImage
import Brent.Paper2.Geometry.LocalSpectralRecovery
import Brent.EmbeddingDimension
import Brent.Paper2.Spectral.ReferenceFrame
import Brent.Paper2.Spectral.PairedImage
import Lean.Util.CollectAxioms

/-! Signature and transitive axiom checks for rational marked images,
ordered algebraic root covers, local spectral recovery, embedding dimension,
and paired matrix frames.

Every public declaration in the eight modules has an explicit signature
check and axiom receipt. The module selection also includes private lemmas,
structure projections, instances, and generated helpers. -/

#check @Brent.Paper2.Geometry.imagePrimeB
#check @Brent.Paper2.Geometry.imagePrimeC
#check @Brent.Paper2.Geometry.strict_image_primes
#check @Brent.Paper2.Geometry.dim_ge_of_strict_below_chain
#check @Brent.Paper2.Geometry.dimension_of_strict_image
#check @Brent.Paper2.Geometry.dimension_succ_of_strict_image
#check @Brent.Paper2.Geometry.core_nine_from_chain
#check @Brent.Paper2.Geometry.AffinePrimeImage.mark
#check @Brent.Paper2.Geometry.AffinePrimeImage.mark_prime
#check @Brent.Paper2.Geometry.OrderedEtaleCover.contraction_strict
#check @Brent.Paper2.Geometry.OrderedEtaleCover.height_eq
#check @Brent.Paper2.Geometry.OrderedEtaleCover.local_dimension_eq
#check @Brent.Paper2.Geometry.OrderedEtaleCover.rootMark
#check @Brent.Paper2.Geometry.OrderedEtaleCover.rootMark_base
#check @Brent.Paper2.Geometry.OrderedEtaleCover.rootMark_root
#check @Brent.Paper2.Geometry.OrderedEtaleCover.under_rootMark
#check @Brent.Paper2.Geometry.OrderedEtaleCover.root_local_dimension
#check @Brent.Paper2.Geometry.OrderedEtaleCover.standardPair
#check @Brent.Paper2.Geometry.OrderedEtaleCover.standardMark
#check @Brent.Paper2.Geometry.OrderedEtaleCover.derivative_unit_at_root
#check @Brent.Paper2.Geometry.OrderedEtaleCover.Tower
#check @Brent.Paper2.Geometry.OrderedEtaleCover.exists_tower
#check @Brent.Paper2.Geometry.AffinePrimeImage.imageMark
#check @Brent.Paper2.Geometry.AffinePrimeImage.imageMark_comap
#check @Brent.Paper2.Geometry.AffinePrimeImage.LocalImage
#check @Brent.Paper2.Geometry.AffinePrimeImage.localQuotient
#check @Brent.Paper2.Geometry.AffinePrimeImage.localQuotient_map
#check @Brent.Paper2.Geometry.AffinePrimeImage.localQuotient_surjective
#check @Brent.Paper2.Geometry.AffinePrimeImage.map_zero_iff
#check @Brent.Paper2.Geometry.AffinePrimeImage.local_kernel_le
#check @Brent.Paper2.Geometry.AffinePrimeImage.lower_at_mark
#check @Brent.Paper2.Geometry.AffinePrimeImage.quotient_dimension_succ
#check @Brent.Paper2.Geometry.AffinePrimeImage.local_image_dimension_succ
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.residue
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.residue_base
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.unit_of_residue
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.Local
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.base
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.roots
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.root_mark
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.base_mark
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.root_eval
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.separation
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.split_charpoly
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.strict_base_comap
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.frame_of_split
#check @Brent.Paper2.Geometry.LocalSpectralRecovery.exists_matrix_cover
#check @Brent.sub_C_eval_mem_span
#check @Brent.ker_eval_eq_span
#check @Brent.Decomposition.jacobianEntry_eq_sum
#check @Brent.Decomposition.jacobianColumn_map
#check @Brent.Decomposition.entry_map
#check @Brent.Decomposition.translated
#check @Brent.Decomposition.translated_coordinates
#check @Brent.Decomposition.equation_eq_expansion
#check @Brent.toPointLocalRing
#check @Brent.maximalIdeal_pointLocalRing
#check @Brent.toPointLocalRing_apply
#check @Brent.pointLocalDimension_le
#check @Brent.Paper2.Spectral.ReferenceFrame.diagonalUnit
#check @Brent.Paper2.Spectral.ReferenceFrame.rightUnit
#check @Brent.Paper2.Spectral.ReferenceFrame.rightUnit_val
#check @Brent.Paper2.Spectral.ReferenceFrame.reference_rows
#check @Brent.Paper2.Spectral.ReferenceFrame.projector_reference_factor
#check @Brent.Paper2.Spectral.PairedFrames.flatten_image_eq

#print axioms Brent.Paper2.Geometry.imagePrimeB
#print axioms Brent.Paper2.Geometry.imagePrimeC
#print axioms Brent.Paper2.Geometry.strict_image_primes
#print axioms Brent.Paper2.Geometry.dim_ge_of_strict_below_chain
#print axioms Brent.Paper2.Geometry.dimension_of_strict_image
#print axioms Brent.Paper2.Geometry.dimension_succ_of_strict_image
#print axioms Brent.Paper2.Geometry.core_nine_from_chain
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.mark
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.mark_prime
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.contraction_strict
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.height_eq
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.local_dimension_eq
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.rootMark
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.rootMark_base
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.rootMark_root
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.under_rootMark
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.root_local_dimension
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.standardPair
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.standardMark
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.derivative_unit_at_root
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.Tower
#print axioms Brent.Paper2.Geometry.OrderedEtaleCover.exists_tower
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.imageMark
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.imageMark_comap
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.LocalImage
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.localQuotient
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.localQuotient_map
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.localQuotient_surjective
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.map_zero_iff
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.local_kernel_le
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.lower_at_mark
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.quotient_dimension_succ
#print axioms Brent.Paper2.Geometry.AffinePrimeImage.local_image_dimension_succ
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.residue
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.residue_base
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.unit_of_residue
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.Local
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.base
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.roots
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.root_mark
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.base_mark
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.root_eval
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.separation
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.split_charpoly
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.strict_base_comap
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.frame_of_split
#print axioms Brent.Paper2.Geometry.LocalSpectralRecovery.exists_matrix_cover
#print axioms Brent.sub_C_eval_mem_span
#print axioms Brent.ker_eval_eq_span
#print axioms Brent.Decomposition.jacobianEntry_eq_sum
#print axioms Brent.Decomposition.jacobianColumn_map
#print axioms Brent.Decomposition.entry_map
#print axioms Brent.Decomposition.translated
#print axioms Brent.Decomposition.translated_coordinates
#print axioms Brent.Decomposition.equation_eq_expansion
#print axioms Brent.toPointLocalRing
#print axioms Brent.maximalIdeal_pointLocalRing
#print axioms Brent.toPointLocalRing_apply
#print axioms Brent.pointLocalDimension_le
#print axioms Brent.Paper2.Spectral.ReferenceFrame.diagonalUnit
#print axioms Brent.Paper2.Spectral.ReferenceFrame.rightUnit
#print axioms Brent.Paper2.Spectral.ReferenceFrame.rightUnit_val
#print axioms Brent.Paper2.Spectral.ReferenceFrame.reference_rows
#print axioms Brent.Paper2.Spectral.ReferenceFrame.projector_reference_factor
#print axioms Brent.Paper2.Spectral.PairedFrames.flatten_image_eq

open Lean in
run_cmd do
  let env ← getEnv
  let targetModules : List Name := [
    `Brent.Paper2.PrimeImages,
    `Brent.Paper2.Geometry.RationalMark,
    `Brent.Paper2.Geometry.OrderedEtaleCover,
    `Brent.Paper2.Geometry.AffinePrimeImage,
    `Brent.Paper2.Geometry.LocalSpectralRecovery,
    `Brent.EmbeddingDimension,
    `Brent.Paper2.Spectral.ReferenceFrame,
    `Brent.Paper2.Spectral.PairedImage
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some index =>
      if targetModules.contains (env.header.moduleNames[index]!) then
        names.push name
      else
        names
    | none => names
  if declarations.isEmpty then
    throwError "No local geometry declarations were found for the trust audit"
  let mut state : Lean.CollectAxioms.State := {}
  for declaration in declarations do
    let (_, nextState) := ((Lean.CollectAxioms.collect declaration).run env).run state
    state := nextState
    for dependency in state.axioms do
      unless allowed.contains dependency do
        throwError "Unexpected axiom {dependency} in {declaration}"
  logInfo m!"Local geometry axiom audit passed for {declarations.size} declarations."
