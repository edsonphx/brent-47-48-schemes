import Brent.Paper2.Nonlinear.RulingGraphNumerator
import Brent.Paper2.Nonlinear.DonorDivisionBoundaryA
import Brent.Paper2.Nonlinear.SourceAffineBinding
import Brent.Paper2.Nonlinear.ActualAffineInverse

/-! The determinant remainder of the actual reduced donor pencil is
a graph-only two-vector times a common square in the source variables.

The nine nonzero (s,r) coefficient rows in the original boundary-f189
certificate form this square exactly. The definitions below use the
actual polynomial matrices DonorPolynomial.P, rather than the archived
determinant coefficients as independent inputs. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
open scoped BigOperators
open PhysicalSource SourceAlternating
open GraphReflection DonorDivisionBoundary
open RulingGraphNumerator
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

def graphSquare (p : Base K) : K :=
  (PhysicalSource.L p)^2+
    p.A*(p.A-p.T)^2*(p.T+1)^2*p.w^2*(p.z+2)^2

def prototype0 (p : Base K) : K := p.A*cgDen p*graphSquare p
def prototype1 (p : Base K) : K :=
  -PhysicalSource.L p*((p.w+p.z)*graphSquare p+4*p.A*p.T*p.w*G p)

def j5 (p : Base K) := (p.A-p.T)*p.z-2*p.T
def j6 (p : Base K) := (p.A-p.T)*p.z+2*p.A
def j12 (p : Base K) := (p.T+1)*p.z+2
def j13 (p : Base K) := (p.T+1)*p.z+2*p.T
def wSquare (p : Base K) := (p.A+1)*k p*(p.z+2)*p.w^2
def pp (p : Base K) :=
  p.z*(j5 p)^2+2*(p.z+1)*(p.A-p.T)*j5 p*p.w+wSquare p
def qq (p : Base K) :=
  p.z*(j6 p)^2+2*(p.z+1)*(p.A-p.T)*j6 p*p.w+wSquare p
def pqPlus (p : Base K) :=
  p.z*j5 p*j6 p+2*p.w*((p.A-p.T)^2*p.z*(p.z+2)+
    p.A*p.T^2*p.z-2*p.A*p.T-p.A*p.z-2*p.A)+wSquare p
def pqMinus (p : Base K) :=
  p.z*j5 p*j6 p+2*p.w*((p.A-p.T)^2*p.z*(p.z+2)-
    p.A*p.T^2*p.z-2*p.A*p.T^2-2*p.A*p.T+p.A*p.z)+wSquare p

def sourceSquareRoot (p : Base K) :=
  (p.T+1)*j6 p*pp p*p.s^2*p.r+
    (p.A-p.T)*j13 p*pqPlus p*p.s*p.r^2+
    (p.A-p.T)*j12 p*pqMinus p*p.s+
    (p.T+1)*j5 p*qq p*p.r

def common (p : Base K) : K :=
  p.z*((p.s+p.r)*(p.s*p.r+1))^2*(p.w+p.z)^2*
    (p.z+1)^4*(p.z+2)*(sourceSquareRoot p)^2

def remainder0 (p : Base K) : K :=
  (cgDen p)^3*coeffP p 0+p.A*(cgDen p)^3*coeffP p 2-
    p.A*cgNum p*(cgDen p)^2*coeffP p 3+
    p.A*((cgNum p)^2*cgDen p+p.A*(cgDen p)^3)*coeffP p 4

def remainder1 (p : Base K) : K :=
  (cgDen p)^3*coeffP p 1-cgNum p*(cgDen p)^2*coeffP p 2+
    ((cgNum p)^2*cgDen p+p.A*(cgDen p)^3)*coeffP p 3-
    ((cgNum p)^3+2*p.A*cgNum p*(cgDen p)^2)*coeffP p 4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Denominator-cleared remainder, constant coordinate.
The square factorization is the compact form of the original
nine source-coefficient identities. -/
theorem remainder0_factor (p : Base K) :
    remainder0 p=common p*prototype0 p := by
  simp [remainder0,common,prototype0,graphSquare,sourceSquareRoot,pp,qq,pqPlus,pqMinus,
    j5,j6,j12,j13,wSquare,cgNum,cgDen,coeffP,coefficient,rowChoose,
    DonorPolynomial.P,DonorPolynomial.smallH,DonorPolynomial.smallH0,
    DonorPolynomial.smallH1,DonorPolynomial.rowWeight,DonorPolynomial.graphPoly,
    G,G0,k,f,W,PhysicalSource.L,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Denominator-cleared remainder, linear coordinate. -/
theorem remainder1_factor (p : Base K) :
    remainder1 p=common p*prototype1 p := by
  simp [remainder1,common,prototype1,graphSquare,sourceSquareRoot,pp,qq,pqPlus,pqMinus,
    j5,j6,j12,j13,wSquare,cgNum,cgDen,coeffP,coefficient,rowChoose,
    DonorPolynomial.P,DonorPolynomial.smallH,DonorPolynomial.smallH0,
    DonorPolynomial.smallH1,DonorPolynomial.rowWeight,DonorPolynomial.graphPoly,
    G,G0,k,f,W,PhysicalSource.L,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

/-- Graph ratio from the two actual scalar boundary coefficients. -/
def ratioNum (p : Base K) : K := ellN p
def ratioDen (p : Base K) : K := p.A*xN p*(lvN p+F p*(p.z+1))

def v0 (p : Base K) : K :=
  cgDen p*(ratioDen p*b0 p+p.A*ratioNum p*b1 p)
def v1 (p : Base K) : K :=
  cgDen p*(ratioDen p*b1 p+ratioNum p*b0 p)-
    cgNum p*ratioNum p*b1 p

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Only the four graph variables occur in this identity. -/
theorem graph_proportionality (p : Base K) :
    prototype0 p*v1 p=prototype1 p*v0 p := by
  simp [prototype0,prototype1,graphSquare,v0,v1,ratioNum,ratioDen,
    ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,
    RulingGraphNumerator.b0,RulingGraphNumerator.b1,tgNumer,jNumer,
    RulingGraphNumerator.aNumer,RulingGraphNumerator.bNumer,cgDen,cgNum,
    G,G0,k,PhysicalSource.L,Matrix.mul_apply,Matrix.add_apply,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Fin.sum_univ_two]
  ring

theorem actual_pencil_remainder (p : Base K) :
    remainder0 p*v1 p=remainder1 p*v0 p := by
  rw [remainder0_factor,remainder1_factor,mul_assoc,mul_assoc,graph_proportionality]

end Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
