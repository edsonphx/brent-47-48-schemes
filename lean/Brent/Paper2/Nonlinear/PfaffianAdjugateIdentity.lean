import Brent.Paper2.Nonlinear.AdjugatePencilCoefficients
import Brent.Paper2.Nonlinear.PfaffianAdjugate

/-! Ordinary adjugates of alternating four-by-four matrices and of
their linear Pfaffian adjugates. No determinant is cancelled. -/
namespace Brent.Paper2.Nonlinear.PfaffianAdjugate
open Receiving.SpectralCofactorSource
variable {K : Type*} [CommRing K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem adj4_skew (k : Fin 6 → K) :
    adj4 (SkewProduct.skew k)=SkewProduct.pf k • adj k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj4,adj,star,SkewProduct.skew,SkewProduct.pf,SmallDet.det3,
      Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
      Fin.succAbove,Fin.succ,Fin.castSucc] <;> ring

theorem adj4_adj (k : Fin 6 → K) :
    adj4 (adj k)=SkewProduct.pf k • SkewProduct.skew k := by
  rw [adj,adj4_skew]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,star,SkewProduct.skew,SkewProduct.pf,
      Matrix.smul_apply,smul_eq_mul] <;> ring

end Brent.Paper2.Nonlinear.PfaffianAdjugate
