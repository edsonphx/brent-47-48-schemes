import Brent.Paper2.Nonlinear.SourceEvenDet
import Brent.Paper2.Nonlinear.CubicBalance

/-! The four actual receiving slices in the common donor column gauge.
The odd rows require one additional factor z+1; in particular the
(2,2) entry of the odd reflected graph contains the corrected
4*A*T*w*(z+2) summand. All identities below are full-field identities. -/
namespace Brent.Paper2.Nonlinear.SourceReceiverPolynomial
open PhysicalSource SourceEvenDet
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def oddGraph (b : Base K) (h : Fin 4) : Fin 4 → K :=
  let A:=b.A; let T:=b.T; let z:=b.z; let w:=b.w
  let u:=(b.s+b.r)*(b.s*b.r+1)
  if h=2 then
    ![-(A+T)*u*(w+z)*(z+2),
      -A*(T-1)*u*(w+z)*(z+2)*W b,
      u*(L b+4*A*T*w*(z+2)),
      -A*(A+T)*(T-1)*u*(w+z)*(z+2)]
  else
    ![(T-1)*u*(z+2)*w,
      A*(A+T)*u*(z+2)*w*f b,
      -(T-1)*u*(z+2)*w*(A+T),
      u*A*((T-1)^2*w*(z+2)-4*T*(z+1)^2)]

def graph (b : Base K) (h : Fin 4) : Fin 4 → K :=
  if h.val<2 then
    fun i => (b.z+1)*recvGraph b (Fin.ofNat 2 h.val) i
  else oddGraph b h

def P (b : Base K) (h : Fin 4) : M4 :=
  fun i j => (b.z+1)*recvWeight b i*DonorPolynomial.smallH b h i j-
    (if i=j then graph b h i else 0)

def raw (b : Base K) (h : Fin 4) : M4 :=
  H b h-diag (Eprime b h)

def den (b : Base K) : K := (b.z+1)*recvDen b

theorem den_ne (b : Base K) (u : UnitOpen b) : den b≠0 :=
  mul_ne_zero u.z1 (recvDen_ne b u)

theorem den_flip (b : Base K) : den (flip b)= -den b := by
  simp [den,recvDen_flip,flip]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem binding (b : Base K) (u : UnitOpen b) (h i j : Fin 4) :
    recvRow b i*P b h i j*DonorPolynomial.colScale b j=
      den b*raw b h i j := by
  fin_cases h
  · have hh := recv_binding b u 0 i j
    change recvRow b i*((b.z+1)*recvWeight b i*DonorPolynomial.smallH b 0 i j-
      (if i=j then (b.z+1)*recvGraph b 0 i else 0))*DonorPolynomial.colScale b j=
      den b*raw b 0 i j
    by_cases hij : i=j <;>
      simp [recvP,recvRaw,den,raw,hij] at hh ⊢ <;> linear_combination (b.z+1)*hh
  · have hh := recv_binding b u 1 i j
    change recvRow b i*((b.z+1)*recvWeight b i*DonorPolynomial.smallH b 1 i j-
      (if i=j then (b.z+1)*recvGraph b 1 i else 0))*DonorPolynomial.colScale b j=
      den b*raw b 1 i j
    by_cases hij : i=j <;>
      simp [recvP,recvRaw,den,raw,hij] at hh ⊢ <;> linear_combination (b.z+1)*hh
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [P,graph,oddGraph,raw,den,recvRow,recvDen,recvWeight,
        DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
        DonorPolynomial.colScale,DonorPolynomial.denominator,
        DonorPolynomial.graphDen,H,Hpoly,H0,H1,diag,Eprime,Eraw,pair,
        reflectScale,sourceDen,k,flipT,oddSign,columnSign,
        Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;>
      field_simp [u.A,u.T,u.A1,u.k,u.sr,u.sr1,u.G,u.wz,u.z2,u.w,u.z1,u.z] <;> ring

theorem factor (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    raw b h=(den b)⁻¹ •
      (Matrix.diagonal (recvRow b)*P b h*
        Matrix.diagonal (DonorPolynomial.colScale b)) := by
  ext i j
  have hh := binding b u h i j
  simp [Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_eq_mul]
  field_simp [den_ne b u] <;> linear_combination -hh

-- All four receiver matrices have the same diagonal row and column
-- factors as the donor after clearing one further scalar.
def commonDen (b : Base K) : K := b.A*b.z*b.w*(b.w+b.z)*G b
def commonRow (b : Base K) : Fin 4 → K :=
  ![b.w*(b.w+b.z)*(G b)^2,
    b.w*(b.w+b.z),
    b.z*(b.w+b.z)^2*(b.z+2)*G b,
    b.z*b.w^2*(b.z+2)*G b]

def Rpoly (b : Base K) (h : Fin 4) : M4 :=
  Matrix.diagonal (commonRow b)*
    (if h.val%2=0 then b.A • P b (pair h) else -P b (pair h))

theorem commonDen_ne (b : Base K) (u : UnitOpen b) : commonDen b≠0 := by
  simp [commonDen,u.A,u.z,u.w,u.wz,u.G]

theorem row_ratio (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    commonDen b * (recvRow b i) * DonorPolynomial.denominator b =
      b.A * commonRow b i * DonorPolynomial.rowScale b i * den b := by
  fin_cases i <;>
    simp [commonDen,commonRow,recvRow,den,recvDen,
      DonorPolynomial.rowScale,DonorPolynomial.denominator,DonorPolynomial.graphDen] <;> ring

/-- The common row ratio is exact, not a normalization obtained by
sampling the actual matrices at the rational anchor. -/
theorem common_factor (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    commonDen b • receiver b h=
      (DonorPolynomial.denominator b)⁻¹ •
        (Matrix.diagonal (DonorPolynomial.rowScale b)*Rpoly b h*
          Matrix.diagonal (DonorPolynomial.colScale b)) := by
  have hh : receiver b h=
      (if h.val%2=0 then (1:K) else -b.A⁻¹) • raw b (pair h) := by
    fin_cases h <;> simp [receiver,raw,pair]
  rw [hh,factor b u]
  ext i j
  have hr := row_ratio b u i
  fin_cases h <;>
    simp [Rpoly,Matrix.smul_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      smul_eq_mul,pair,Matrix.neg_apply] at hr ⊢ <;>
    field_simp [den_ne b u,DonorPolynomial.denominator_ne b u,u.A] <;>
    first
    | linear_combination (P b 1 i j*DonorPolynomial.colScale b j)*hr
    | linear_combination -(P b 0 i j*DonorPolynomial.colScale b j)*hr
    | linear_combination (P b 3 i j*DonorPolynomial.colScale b j)*hr
    | linear_combination -(P b 2 i j*DonorPolynomial.colScale b j)*hr

end Brent.Paper2.Nonlinear.SourceReceiverPolynomial
