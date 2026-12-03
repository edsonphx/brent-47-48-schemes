import Brent.Paper2.Nonlinear.DonorPencilPolynomialData

noncomputable section

/-! Row-multilinear coefficients of the original donor determinant pencil. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
open scoped BigOperators
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rowChoose (B C : M4 (K:=K)) (v : Fin 4 → Bool) : M4 (K:=K) :=
  fun i j => if v i then C i j else B i j

def coefficient (B C : M4 (K:=K)) (i : Fin 5) : K :=
  ![SmallDet.det4 B,
    SmallDet.det4 (rowChoose B C ![true,false,false,false])+
      SmallDet.det4 (rowChoose B C ![false,true,false,false])+
      SmallDet.det4 (rowChoose B C ![false,false,true,false])+
      SmallDet.det4 (rowChoose B C ![false,false,false,true]),
    SmallDet.det4 (rowChoose B C ![true,true,false,false])+
      SmallDet.det4 (rowChoose B C ![true,false,true,false])+
      SmallDet.det4 (rowChoose B C ![true,false,false,true])+
      SmallDet.det4 (rowChoose B C ![false,true,true,false])+
      SmallDet.det4 (rowChoose B C ![false,true,false,true])+
      SmallDet.det4 (rowChoose B C ![false,false,true,true]),
    SmallDet.det4 (rowChoose B C ![false,true,true,true])+
      SmallDet.det4 (rowChoose B C ![true,false,true,true])+
      SmallDet.det4 (rowChoose B C ![true,true,false,true])+
      SmallDet.det4 (rowChoose B C ![true,true,true,false]),
    SmallDet.det4 C] i

def coeffP (p : Base K) := coefficient (DonorPolynomial.P p 0) (DonorPolynomial.P p 1)

def polynomialP (p : Base K) : Polynomial K :=
  SmallDet.det4 ((DonorPolynomial.P p 0).map (Polynomial.C : K →+* Polynomial K)+
    (Polynomial.X : Polynomial K) •
      (DonorPolynomial.P p 1).map (Polynomial.C : K →+* Polynomial K))

/-- The full polynomial equality is verified by row multilinearity
with the entries of the two matrices kept opaque. -/
theorem pencil_expansion (B C : M4 (K:=K)) :
    SmallDet.det4 (B.map (Polynomial.C : K →+* Polynomial K)+
      (Polynomial.X : Polynomial K) • C.map (Polynomial.C : K →+* Polynomial K))=
      ∑ i : Fin 5,Polynomial.C (coefficient B C i)*Polynomial.X^i.val := by
  simp [coefficient,rowChoose,SmallDet.det4,SmallDet.det3,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,Fin.succAbove,Fin.castSucc,Fin.succ,map_add,map_mul,map_sub]
  ring

theorem polynomialP_coeff (p : Base K) (i : Fin 5) :
    (polynomialP p).coeff i.val=coeffP p i := by
  rw [polynomialP,pencil_expansion,coeffP]
  fin_cases i <;> simp [Fin.sum_univ_succ,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]

end Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
