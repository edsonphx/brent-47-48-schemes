import Brent.Paper2.Nonlinear.DonorPolynomialBinding
import Mathlib.Tactic.LinearCombination

/-! Exact homogeneous even pencil determinants for the actual source.
The equalities are polynomial coefficient identities over characteristic zero. -/
namespace Brent.Paper2.Nonlinear.SourceEvenDet
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem donor_poly (b : Base K) (x y : K) :
    (x • DonorPolynomial.P b 0+y • DonorPolynomial.P b 1).det =
    (x • DonorPolynomial.P (flip b) 0+y • DonorPolynomial.P (flip b) 1).det := by
  rw [← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,flip,G,G0,k,f,W,L,Matrix.add_apply,
    Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem donor_factor (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    donor b h=(DonorPolynomial.denominator b)⁻¹ •
      (Matrix.diagonal (DonorPolynomial.rowScale b)*DonorPolynomial.P b h*
        Matrix.diagonal (DonorPolynomial.colScale b)) := by
  ext i j
  have hh := DonorPolynomial.reduced_binding b u h i j
  simp [Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul]
  field_simp [DonorPolynomial.denominator_ne b u] <;> linear_combination -hh

theorem donor_pencil (b : Base K) (u : UnitOpen b) (x y : K) :
    (x • donor b 0+y • donor b 1).det=
      (x • donor (flip b) 0+y • donor (flip b) 1).det := by
  have hf (p : Base K) (v : UnitOpen p) :
      x • donor p 0+y • donor p 1=(DonorPolynomial.denominator p)⁻¹ •
      (Matrix.diagonal (DonorPolynomial.rowScale p)*
        (x • DonorPolynomial.P p 0+y • DonorPolynomial.P p 1)*
        Matrix.diagonal (DonorPolynomial.colScale p)) := by
    rw [donor_factor p v 0,donor_factor p v 1]
    ext i j
    simp [Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_mul,
      Matrix.mul_diagonal,smul_eq_mul] <;> ring
  rw [hf b u,hf (flip b) u.flip]
  simp only [Matrix.det_smul,Matrix.det_mul,Fintype.card_fin,
    DonorPolynomial.rowScale_flip,DonorPolynomial.colScale_flip,
    DonorPolynomial.denominator_flip,inv_neg,donor_poly b x y]
  ring

def recvDen (b : Base K) : K :=
  DonorPolynomial.denominator b*b.z*b.A*b.T*(b.A+1)*k b

def recvRow (b : Base K) : Fin 4 → K :=
  let A:=b.A; let T:=b.T; let z:=b.z; let w:=b.w
  ![T*(z+1)*(w+z)*(z+2)*w*A*(A+1)^2*k b^2*G b,
    T*(z+1)*(w+z)*(z+2)*w*A*(A+1)*k b^2,
    T*z*(z+1)*(w+z)*(z+2)*A*(A+1)*k b*G b,
    z*(z+1)*(z+2)*w*T^2*A*(A+1)*k b*G b]

def recvWeight (b : Base K) : Fin 4 → K :=
  ![b.z,b.z*G b,b.w,b.w+b.z]

def recvGraph (b : Base K) (h : Fin 2) : Fin 4 → K :=
  let A:=b.A; let T:=b.T; let z:=b.z; let w:=b.w
  let u:=(b.s+b.r)*(b.s*b.r+1)
  if h=0 then
    ![u*(w+z)*(z+2)*(A-T),
      -(T+1)*u*(w+z)*(z+2)*A*W b,
      u*L b,-(T+1)*u*(w+z)*(z+2)*A*(A-T)]
  else
    ![(T+1)*u*(z+2)*w,
      -u*f b*(z+2)*w*A*(A-T),
      (T+1)*u*(z+2)*w*(A-T),
      -u*A*((T+1)^2*w*(z+2)-4*T)]

def recvP (b : Base K) (h : Fin 2) : M4 (K := K) :=
  fun i j => recvWeight b i*DonorPolynomial.smallH b (Fin.castLE (by decide) h) i j-
    (if i=j then recvGraph b h i else 0)

def recvRaw (b : Base K) (h : Fin 2) : M4 (K := K) :=
  H b (Fin.castLE (by decide) h)-diag (Eprime b (Fin.castLE (by decide) h))

theorem recvDen_ne (b : Base K) (u : UnitOpen b) : recvDen b≠0 := by
  simp [recvDen,DonorPolynomial.denominator_ne b u,u.z,u.A,u.T,u.A1,k,u.k]

theorem recvDen_flip (b : Base K) : recvDen (flip b)= -recvDen b := by
  simp [recvDen,DonorPolynomial.denominator_flip,flip,k] <;> ring

theorem recvRow_flip (b : Base K) : recvRow (flip b)=recvRow b := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem recv_binding (b : Base K) (u : UnitOpen b) (h : Fin 2) (i j : Fin 4) :
    recvRow b i*recvP b h i j*DonorPolynomial.colScale b j=
      recvDen b*recvRaw b h i j := by
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [recvRow,recvP,recvRaw,recvWeight,recvGraph,recvDen,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.colScale,DonorPolynomial.denominator,DonorPolynomial.graphDen,
      H,Hpoly,H0,H1,diag,Eprime,Eraw,pair,reflectScale,sourceDen,
      Matrix.sub_apply,k] <;>
    field_simp [u.A,u.T,u.A1,u.k,u.sr,u.sr1,u.G,u.wz,u.z2,u.w,u.z1,u.z] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem receiver_poly (b : Base K) (x y : K) :
    (x • recvP b 0+y • recvP b 1).det=
      (x • recvP (flip b) 0+y • recvP (flip b) 1).det := by
  rw [← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,recvP,recvWeight,recvGraph,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    flip,G,G0,k,f,W,L,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem recv_factor (b : Base K) (u : UnitOpen b) (h : Fin 2) :
    recvRaw b h=(recvDen b)⁻¹ •
      (Matrix.diagonal (recvRow b)*recvP b h*
        Matrix.diagonal (DonorPolynomial.colScale b)) := by
  ext i j
  have hh := recv_binding b u h i j
  simp [Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul]
  field_simp [recvDen_ne b u] <;> linear_combination -hh

theorem receiver_raw_pencil (b : Base K) (u : UnitOpen b) (x y : K) :
    (x • recvRaw b 0+y • recvRaw b 1).det=
      (x • recvRaw (flip b) 0+y • recvRaw (flip b) 1).det := by
  have hf (p : Base K) (v : UnitOpen p) :
      x • recvRaw p 0+y • recvRaw p 1=(recvDen p)⁻¹ •
      (Matrix.diagonal (recvRow p)*(x • recvP p 0+y • recvP p 1)*
        Matrix.diagonal (DonorPolynomial.colScale p)) := by
    rw [recv_factor p v 0,recv_factor p v 1]
    ext i j
    simp [Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_mul,
      Matrix.mul_diagonal,smul_eq_mul] <;> ring
  rw [hf b u,hf (flip b) u.flip]
  simp only [Matrix.det_smul,Matrix.det_mul,Fintype.card_fin,recvRow_flip,
    DonorPolynomial.colScale_flip,recvDen_flip,inv_neg,receiver_poly b x y]
  ring

end Brent.Paper2.Nonlinear.SourceEvenDet
