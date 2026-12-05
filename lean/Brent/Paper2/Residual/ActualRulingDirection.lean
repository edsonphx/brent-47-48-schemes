import Brent.Paper2.Residual.ActualRulingClosed
import Brent.Paper2.Nonlinear.ActualCubic
import Brent.Paper2.Nonlinear.DonorDivisionBoundaryA
import Brent.Paper2.Nonlinear.SourceAlternating

/-! Exact graph-only direction of the ruling.  In the original
quartic remainder, the two entries have a common scalar depending
on s,r.  The ratio is independent of these two coordinates.
This removes the characteristic quartic and the ruling inverse
from the subsequent receiving certificates. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDirection
open PhysicalSource GraphReflection DonorDivisionBoundary
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def n (p : Base K) : K :=
  BN p 0 0*(2*p.A*(xN p)^2+(BN p 0 0)^2-BN p 0 0*BN p 1 1)

def d (p : Base K) : K :=
  p.A*xN p*(p.A*(xN p)^2+(BN p 0 0)^2)

def cd (p : Base K) : K := SourceAlternating.cgDen p
def cn (p : Base K) : K := SourceAlternating.cgNum p

theorem cd_x (p : Base K) : cd p= -xN p := by
  simp [cd,SourceAlternating.cgDen,xN,BN] <;> ring

theorem cn_B (p : Base K) : cn p=BN p 1 1-BN p 0 0 := by
  simp [cn,SourceAlternating.cgNum,BN,PhysicalSource.L] <;> ring

theorem cd_ne (b : GraphBase K) (u : GraphOpen b) : cd b.physical≠0 := by
  rw [cd_x]; exact neg_ne_zero.mpr (xN_ne b u)

def coeff (p : Base K) : Fin 5 → K :=
  let a := DonorPolynomial.P p 0
  let b := DonorPolynomial.P p 1
  let c := ActualCubic.coeff a b 0
  ![SmallDet.det4 a,c.c,c.cc,c.ccc,SmallDet.det4 b]

theorem det_pencil (p : Base K) (x : K) :
    (DonorPolynomial.P p 0+x • DonorPolynomial.P p 1).det =
      ∑ i : Fin 5,coeff p i*x^i.val := by
  have h := ActualCubic.det_expand (DonorPolynomial.P p 0)
    (DonorPolynomial.P p 1) (0 : M4 (K:=K)) x 0
  rw [← SmallDet.det4_eq]
  simp only [zero_smul,add_zero] at h
  rw [h]
  simp [coeff,CubicReduction.eval,SmallDet.det4_eq,Matrix.det_smul,
    Fin.sum_univ_succ]
  <;> ring

def rem0 (p : Base K) : K :=
  let c:=cd p; let e:=cn p; let A:=p.A; let q:=coeff p
  c^4*(q 0+A*q 2+A^2*q 4)-A*c^3*e*q 3+A*c^2*e^2*q 4

def rem1 (p : Base K) : K :=
  let c:=cd p; let e:=cn p; let A:=p.A; let q:=coeff p
  c^4*(q 1+A*q 3)-c^3*e*(q 2+2*A*q 4)+c^2*e^2*q 3-c*e^3*q 4

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The coefficient certificate is an integer polynomial identity
in the six physical variables.  In particular it is not inferred
from the rational mark or from modular evaluation. -/
theorem exact_remainder (p : Base K) :
    n p*rem0 p+d p*rem1 p=0 := by
  simp [n,d,rem0,rem1,cd,cn,SourceAlternating.cgDen,
    SourceAlternating.cgNum,xN,BN,coeff,ActualCubic.coeff,
    ActualCubic.rowDet,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,G,G0,k,f,W,PhysicalSource.L,
    SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  <;> ring

/-- The characteristic polynomial used by the actual ruling is the
donor determinant pencil divided by its reference determinant.
Only invertible diagonal factors are cancelled. -/
theorem det_pencil_binding (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) (x : K) :
    (DonorPolynomial.P b.physical 0+x • DonorPolynomial.P b.physical 1).det =
      DonorAlgebra.delta b.physical*
        (block (X b) 0+x • (1 : M4 (K:=K))).det := by
  let p:=b.physical
  let M:=block (X b) 0
  let L : M4 (K:=K) := (DonorPolynomial.denominator p)⁻¹ •
    Matrix.diagonal (DonorPolynomial.rowScale p)
  let R : M4 (K:=K) := Matrix.diagonal (DonorPolynomial.colScale p)
  have h0 : donor p 0=L*DonorPolynomial.P p 0*R := by
    rw [SourceEvenDet.donor_factor p u.physical]
    simp [L,R,Matrix.smul_mul]
  have h1 : donor p 1=L*DonorPolynomial.P p 1*R := by
    rw [SourceEvenDet.donor_factor p u.physical]
    simp [L,R,Matrix.smul_mul]
  have hx : M*donor p 1=donor p 0 := by
    have h := congrArg (fun A : M8 (K:=K) => block A 0) (donor_zero b hd)
    rw [CubicBalance.block_mul _ _ (CubicBalance.even_X b hd),
      CubicBalance.block_donor _ _ (by decide),
      CubicBalance.block_donor _ _ (by decide)] at h
    simpa [p,M] using h
  have he : (M+x • (1 : M4 (K:=K)))*donor p 1=
      L*(DonorPolynomial.P p 0+x • DonorPolynomial.P p 1)*R := by
    rw [Matrix.add_mul,Matrix.smul_mul,one_mul,hx,h0,h1]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have hL : L.det≠0 := by
    simp only [L,Matrix.det_smul,Matrix.det_diagonal,inv_ne_zero,
      DonorPolynomial.denominator_ne p u.physical]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero
      (DonorPolynomial.denominator_ne p u.physical)))
      (Finset.prod_ne_zero_iff.mpr fun i _ => DonorPolynomial.rowScale_ne p u.physical i)
  have hR : R.det≠0 := by
    dsimp only [R]
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => DonorPolynomial.colScale_ne p u.physical i
  have h := congrArg Matrix.det he
  simp only [Matrix.det_mul,h1] at h
  simp only [Matrix.det_mul] at h
  apply mul_left_cancel₀ (mul_ne_zero hL hR)
  unfold DonorAlgebra.delta
  linear_combination -h

theorem charpoly_eval (M : M4 (K:=K)) (x : K) :
    (-M).charpoly.eval x=(M+x • (1 : M4 (K:=K))).det := by
  rw [SmallDet.charpoly_formula,← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,SmallDet.c1,SmallDet.c2,
    SmallDet.c3,SmallDet.principal2,Matrix.neg_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  <;> ring

theorem coeff_binding (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) (i : Fin 5) :
    coeff b.physical i=DonorAlgebra.delta b.physical*
      SmallDet.coeff (-block (X b) 0) i.val := by
  let p:=b.physical
  have he : (∑ j : Fin 5,Polynomial.C (coeff p j)*Polynomial.X^j.val) =
      Polynomial.C (DonorAlgebra.delta p)*(-block (X b) 0).charpoly := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    rw [← det_pencil,det_pencil_binding b u hd,charpoly_eval]
  have hi := congrArg (fun f : Polynomial K => f.coeff i.val) he
  rw [Polynomial.coeff_C_mul,← SmallDet.coeff_eq _ i] at hi
  fin_cases i <;>
    simpa [p,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow,Fin.sum_univ_succ] using hi

theorem rem0_binding (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) :
    rem0 b.physical=DonorAlgebra.delta b.physical*(cd b.physical)^4*
      quarticRemainder b 0 := by
  unfold rem0 quarticRemainder
  simp only [coeff_binding b u hd,Fin.sum_univ_succ,powers]
  change _ = DonorAlgebra.delta b.physical*(cd b.physical)^4*_
  rw [show cg b.physical=cn b.physical/cd b.physical from rfl]
  simp
  field_simp [cd_ne b u] <;> ring

theorem rem1_binding (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) :
    rem1 b.physical=DonorAlgebra.delta b.physical*(cd b.physical)^4*
      quarticRemainder b 1 := by
  unfold rem1 quarticRemainder
  simp only [coeff_binding b u hd,Fin.sum_univ_succ,powers]
  rw [show cg b.physical=cn b.physical/cd b.physical from rfl]
  simp
  field_simp [cd_ne b u] <;> ring

theorem actual_remainder (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0)
    (hδ : DonorAlgebra.delta b.physical≠0) :
    n b.physical*quarticRemainder b 0+
      d b.physical*quarticRemainder b 1=0 := by
  have h := exact_remainder b.physical
  rw [rem0_binding b u hd,rem1_binding b u hd] at h
  have he : (DonorAlgebra.delta b.physical*(cd b.physical)^4)*
      (n b.physical*quarticRemainder b 0+
        d b.physical*quarticRemainder b 1)=0 := by
    linear_combination h
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero hδ (pow_ne_zero _ (cd_ne b u)))

/- The following two five-variable identities isolate the graph
geometry from the six-variable donor coefficient calculation. -/
section Scalar

variable (A B C x z : K)
def hs : K := B+C
def ds : K := B*C-A*x^2
def fs : K := 4*ds A B C x*(z+1)^2-(hs B C)^2*z*(z+2)
def ls : K := (z+1)*(fs A B C x z-4*ds A B C x*(z+1)*(z+2))+
  z^2*(hs B C)^2*(z+2)
def va : K := fs A B C x z-2*ds A B C x*(z+1)*(z+2)
def vb : K := hs B C*z*(z+2)
def ea : K := 2*(-(va A B C x z*B+vb B C z*ds A B C x))*(z+1)+
  z*hs B C*(va A B C x z+vb B C z*C)
def eb : K := -A*x*(fs A B C x z*(z+1)+ls A B C x z)
def k0 : K := -4*ds A B C x*hs B C*(z+1)*(z+2)
def k1 : K := (z+2)*(4*ds A B C x*(z+1)^2-(hs B C)^2*z^2)
def t0 : K := -A*x*k1 A B C x z
def t1 : K := k0 A B C x z+B*k1 A B C x z

theorem scalar0 :
    x*ea A B C x z*t0 A B C x z-
      (ea A B C x z*(B-C)+x*eb A B C x z)*t1 A B C x z =
      z*(z+2)*(fs A B C x z)^2*(B*(2*A*x^2+B^2-B*C)) := by
  unfold ea eb t0 t1 k0 k1 ls va vb fs ds hs
  ring

theorem scalar1 :
    x*(eb A B C x z*t0 A B C x z-
      ea A B C x z*A*t1 A B C x z) =
      z*(z+2)*(fs A B C x z)^2*(A*x*(A*x^2+B^2)) := by
  unfold ea eb t0 t1 k0 k1 ls va vb fs ds hs
  ring

end Scalar

end Brent.Paper2.Nonlinear.Receiving.RulingDirection
