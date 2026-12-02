import Brent.Paper2.Nonlinear.MatrixPencilSpectralTransfer
import Brent.Paper2.Nonlinear.ActualCrossQuotient

/-! The spectral gate is an identity of determinant pencils, not
equality of determinants at one value of the pencil parameter.

C191(12) gives the required homogeneous determinant identity in
the source field. This file proves its passage through the
affine inverse and into the characteristic polynomial over the
cubic coordinate ring, with cancellation charged explicitly. -/
namespace Brent.Paper2.Nonlinear.CrossSpectralPencil
open scoped BigOperators

variable {R : Type*} [CommRing R]
open CrossPolynomialOperator CrossProjectorBinding

/-- C191(12) to the sixteen divided-difference equations in one
chart. The scalar cancellation is performed inside the coefficient
ring and the cross numerator itself need not vanish. -/
theorem projector_of_pencil (H B J N : M R 8) (q : R) (g : Fin 2)
    (hH : Even8 H) (hB : Even8 B) (hJ : Even8 J)
    (hHJ : H*J=q • (1 : M R 8))
    (hp : (pencil (block H 0) (block B 0)).det=
      (pencil (block H 1) (block B 1)).det)
    (hd : (block H 0).det=(block H 1).det)
    (hq : Function.Injective (fun x : R => q*x)) :
    (projector B J g).mulVec
      (vec (offBlock (CommutatorIdentities.cross B J N) g))=0 := by
  have hh (t : Fin 2) : block H t*block J t=q • (1 : M4 R) := by
    have e := congrArg (fun Z : M R 8 => blockAt8 Z t t) hHJ
    rw [blockAt8_left H J hH t t,blockAt8_smul] at e
    have h1 : blockAt8 (1 : M R 8) t t=1 := by
      ext i j
      fin_cases t <;> fin_cases i <;> fin_cases j <;>
        norm_num [blockAt8,Matrix.one_apply,Fin.ofNat]
    rw [h1] at e
    exact e
  have hc := common_charpoly_of_regular_scalar
    (block H 0) (block H 1) (block B 0) (block B 1)
    (block J 0) (block J 1) q (hh 0) (hh 1) hp hd hq
  have hc' : (block (B*J) 0).charpoly=(block (B*J) 1).charpoly := by
    have e (t : Fin 2) : block (B*J) t=block B t*block J t :=
      blockAt8_left B J hB t t
    rw [e 0,e 1]
    exact hc
  apply projector_cross B J N g hB hJ
  fin_cases g
  · exact hc'
  · exact hc'.symm

end Brent.Paper2.Nonlinear.CrossSpectralPencil
