import Brent.Paper2.Nonlinear.SmallDet
import Brent.Paper2.Nonlinear.SkewProduct

/-! Exact remaining universal determinant identities from the
canonical alternating-product audit, in characteristic-free form. -/
namespace Brent.Paper2.Nonlinear.SkewProduct
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem pfaffian_square (k : Fin 6 → R) :
    SmallDet.det4 (skew k)=pf k*pf k := by
  simp [SmallDet.det4,SmallDet.det3,skew,pf,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem second_coeff (k o : Fin 6 → R) :
    SmallDet.c2 (C k o)=s k o*s k o+2*p k o := by
  simp [SmallDet.c2,SmallDet.principal2,C,s,p,pf,skew,
    Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem row_sum (k o : Fin 6 → R) (i : Fin 4) :
    (∑ j : Fin 4, if i=j then 0 else SmallDet.principal2 (C k o) i j)=
      s k o*C k o i i+p k o := by
  fin_cases i <;>
    simp [SmallDet.principal2,C,s,p,pf,skew,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem third_coeff (k o : Fin 6 → R) :
    SmallDet.c1 (C k o)= -(2*s k o*p k o) := by
  simp [SmallDet.c1,SmallDet.det3,C,s,p,pf,skew,Matrix.mul_apply,
    Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem fourth_coeff (k o : Fin 6 → R) :
    SmallDet.det4 (C k o)=p k o*p k o := by
  rw [SmallDet.det4_eq,C,Matrix.det_mul,← SmallDet.det4_eq,← SmallDet.det4_eq,
    pfaffian_square,pfaffian_square]
  unfold p
  ring

theorem charpoly_square (k o : Fin 6 → R) :
    (C k o).charpoly=(Polynomial.X^2-Polynomial.C (s k o)*Polynomial.X+
      Polynomial.C (p k o))^2 := by
  rw [SmallDet.charpoly_formula,second_coeff,third_coeff,fourth_coeff]
  have h : SmallDet.c3 (C k o)= -(2*s k o) := by
    change -(Matrix.trace (C k o))=_
    rw [trace_identity]
  rw [h]
  simp only [map_neg,map_add,map_mul,map_ofNat]
  ring

end Brent.Paper2.Nonlinear.SkewProduct
