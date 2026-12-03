import Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant
import Brent.Paper2.Nonlinear.DonorDeterminantQuotientData

/-! The source square can be removed from a shifted determinant
using its actual determinant and diagonal cofactors. -/
namespace Brent.Paper2.Nonlinear.WeightedSourceDeterminant
open WeightedDiagonalDeterminant DonorDeterminantQuotientData
variable {R : Type*} [CommRing R]

theorem det_factor (A T t u : R)
    (M : Matrix (Fin 4) (Fin 4) R) (w d : Fin 4 → R)
    (hd : M.det =
      16*A^2*T^2*u^4*t*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t))
    (h0 : principal3 M 0 =
      4*A*T*u^2*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*M 1 1)
    (h1 : principal3 M 1 =
      4*A*T*u^2*(A-T+(T+1)*t)*(A*(T+1)-(A-T)*t)*M 0 0)
    (h2 : principal3 M 2 = 4*A*T*u^2*t*M 3 3)
    (h3 : principal3 M 3 = 4*A*T*u^2*t*M 2 2) :
    (shifted M w (fun i => u*d i)).det =
      u^2*contraction (weights A T t w d)
        ![u^2,u*M 0 0,u*M 1 1,u*M 2 2,u*M 3 3,
          SmallDet.principal2 M 0 1,SmallDet.principal2 M 0 2,
          SmallDet.principal2 M 0 3,SmallDet.principal2 M 1 2,
          SmallDet.principal2 M 1 3,SmallDet.principal2 M 2 3] := by
  rw [det_shifted,hd,h0,h1,h2,h3]
  simp [contraction,weights] <;> ring

end Brent.Paper2.Nonlinear.WeightedSourceDeterminant
