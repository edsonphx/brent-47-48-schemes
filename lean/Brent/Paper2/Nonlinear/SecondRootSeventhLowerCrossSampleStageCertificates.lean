import Brent.Paper2.Nonlinear.SecondRootSeventhLowerCrossSampleStageData
import Brent.Paper2.Nonlinear.CrossProjectorEvaluation

namespace Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness.SeventhPoint
open CrossRuling CrossProjectorEvaluation
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem firstH_eq :
    cache ((rightRef 1).r + (34 : F) • (rightRef 1).u) = firstH := by
  rw [rightRef_table]
  exact Matrix.ext (by decide +kernel)

theorem firstJ_eq :
    cache ((leftRef 1).j0 + (21 : F) • (leftRef 1).j1) = firstJ := by
  rw [leftRef_table]
  exact Matrix.ext (by decide +kernel)

theorem firstA_eq : firstH * firstJ = firstA := by
  exact Matrix.ext (by decide +kernel)

theorem firstJH_eq : firstJ * firstH = firstJH := by
  exact Matrix.ext (by decide +kernel)

theorem firstL_eq : kron (block firstA 1) 1 = firstL := by
  exact Matrix.ext (by decide +kernel)

theorem firstR_eq : kron 1 (block firstA (other 1)).transpose = firstR := by
  exact Matrix.ext (by decide +kernel)

theorem firstL2_eq : firstL * firstL = firstL2 := by
  exact Matrix.ext (by decide +kernel)

theorem firstL3_eq : firstL2 * firstL = firstL3 := by
  exact Matrix.ext (by decide +kernel)

theorem firstR2_eq : firstR * firstR = firstR2 := by
  exact Matrix.ext (by decide +kernel)

theorem firstR3_eq : firstR2 * firstR = firstR3 := by
  exact Matrix.ext (by decide +kernel)

theorem firstLR_eq : firstL * firstR = firstLR := by
  exact Matrix.ext (by decide +kernel)

theorem firstLR2_eq : firstL * firstR2 = firstLR2 := by
  exact Matrix.ext (by decide +kernel)

theorem firstL2R_eq : firstL2 * firstR = firstL2R := by
  exact Matrix.ext (by decide +kernel)

theorem firstCoefficient1 : SmallDet.coeff (block firstA 1) 1 = 237 := by decide +kernel

theorem firstCoefficient2 : SmallDet.coeff (block firstA 1) 2 = 649 := by decide +kernel

theorem firstCoefficient3 : SmallDet.coeff (block firstA 1) 3 = 73 := by decide +kernel

theorem firstPolynomial_eq :
    firstR3 + firstLR2 + firstL2R + firstL3 +
      SmallDet.coeff (block firstA 1) 1 • (1 : M 16) +
      SmallDet.coeff (block firstA 1) 2 • (firstR + firstL) +
      SmallDet.coeff (block firstA 1) 3 • (firstR2 + firstLR + firstL2) =
      firstPolynomial := by
  rw [firstCoefficient1, firstCoefficient2, firstCoefficient3]
  exact Matrix.ext (by decide +kernel)

theorem firstRightFactor_eq : kron 1 (block firstJ (other 1)).transpose = firstRightFactor := by
  exact Matrix.ext (by decide +kernel)

theorem firstProjectorProduct_eq : firstPolynomial * firstRightFactor = sampleP6 := by
  exact Matrix.ext (by decide +kernel)

theorem firstProjector_eq : projector firstH firstJ 1 = sampleP6 := by
  rw [← cachedProjector_eq]
  simp only [cachedProjector, cache_eq]
  rw [firstA_eq, firstL_eq, firstR_eq, firstL2_eq, firstL3_eq,
    firstR2_eq, firstR3_eq, firstLR_eq, firstLR2_eq, firstL2R_eq,
    firstPolynomial_eq, firstRightFactor_eq, firstProjectorProduct_eq]

theorem sampleP_eq : (sample 1 1 6).P = sampleP6 := by
  change projector
    (cache ((rightRef 1).r + (34 : F) • (rightRef 1).u))
    (cache ((leftRef 1).j0 + (21 : F) • (leftRef 1).j1)) 1 = sampleP6
  rw [firstH_eq, firstJ_eq, firstProjector_eq]

end Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness.SeventhPoint
