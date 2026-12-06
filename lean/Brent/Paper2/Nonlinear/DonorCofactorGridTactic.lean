import Brent.Paper2.Nonlinear.DonorCofactorSourceDegree
import Brent.Paper2.Archive.SparseExpressionTactic

/-! Kernel certificates for the source samples of the original reduced donor
words. The source coordinates are fixed only by each theorem statement.
All four original graph coordinates remain arbitrary. -/
namespace Brent.Paper2.Nonlinear.DonorCofactorGrid
open PhysicalSource DonorPolynomial DonorSourceFrame DonorCofactorFrame
open DonorCofactorSourceDegree
open Spectral.CanonicalTargets (adj4 adj4_eq)

macro "donor_grid_certificate" b:term : tactic =>
  `(tactic| (
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [defect,reducedWord,← adj4_eq,adj4,SmallDet.det4,SmallDet.det3,
        reduced,sourceAt,next,PhysicalSource.flip,parity,sourceScale,rowWeight,left,cofactor,
        directions,shift,EvenPencilFrame.leftFrame,EvenPencilFrame.rightCofactor,
        evenPencilFrame,evenPencilDirections,G,G0,k,f,W,L,
        Matrix.mul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.submatrix_apply,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_four,Fin.succAbove,
        Fin.castSucc,Fin.succ,Fin.coe_ofNat_eq_mod] <;>
      sparse_ring [($b).A,($b).T,($b).z,($b).w]))

end Brent.Paper2.Nonlinear.DonorCofactorGrid
