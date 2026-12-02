import Brent.Paper2.Nonlinear.EvenBoundaryDet

/-! Exact reduced polynomial coefficients and diagonal scales of the
original physical donor. The formulas are shared by the independent
binding and cofactor certificates. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial

open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def graphDen (b : Base K) : K :=
  G b*(b.w+b.z)*(b.z+2)*b.w*(b.z+1)
def denominator (b : Base K) : K := 8*sourceDen b*graphDen b
def rowScale (b : Base K) : Fin 4 → K :=
  ![b.w*(b.A+1)*k b*(b.w+b.z)*(b.z+2),
    b.w*k b*(b.w+b.z)*(b.z+2)*G b,
    b.w*G b,b.T*(b.w+b.z)*G b]
def colScale (b : Base K) : Fin 4 → K :=
  ![b.A,k b,b.A*k b,b.A+1]
def rowWeight (b : Base K) : Fin 4 → K :=
  ![G b*(b.z+1),b.z+1,(b.w+b.z)*(b.z+1)*(b.z+2),
    b.w*(b.z+1)*(b.z+2)]

def smallH (b : Base K) (h : Fin 4) : M4 (K := K) :=
  if h=0 then smallH0 b else if h=1 then smallH1 b else
    fun i j => (if j=2 then 1 else -1) *
      (if h=2 then smallH0 (flipT b) else smallH1 (flipT b)) i j

def graphPoly (b : Base K) (h : Fin 4) : Fin 4 → K :=
  let A := b.A; let T := b.T; let z := b.z; let w := b.w
  let u := (b.s+b.r)*(b.s*b.r+1)
  if h=0 then
    ![-A*w*(A-T)*u*(z+1)*f b,
      -A*w*(T+1)*u*(z+1),
      A*z*u*(z+1)*((T+1)^2*w*(z+2)-4*T),
      A*w*z*(A-T)*(T+1)*u*(z+1)*(z+2)]
  else if h=1 then
    ![(T+1)*u*(w+z)*(z+1)*W b,
      (A-T)*u*(w+z)*(z+1),
      -z*(A-T)*(T+1)*u*(w+z)*(z+1)*(z+2),
      -z*u*(z+1)*L b]
  else if h=2 then
    ![-A*w*(A+T)*u*f b,A*w*(T-1)*u,
      -A*z*u*((T-1)^2*w*(z+2)-4*T*(z+1)^2),
      -A*w*z*(A+T)*(T-1)*u*(z+2)]
  else
    ![-(T-1)*u*(w+z)*W b,(A+T)*u*(w+z),
      -z*(A+T)*(T-1)*u*(w+z)*(z+2),
      -z*u*(L b+4*A*T*w*(z+2))]

def P (b : Base K) (h : Fin 4) : M4 (K := K) :=
  fun i j => rowWeight b i*smallH b h i j-
    (if i=j then graphPoly b h i else 0)

theorem graphDen_ne (b : Base K) (u : UnitOpen b) :
    graphDen b≠0 := by
  simp [graphDen,u.G,u.wz,u.z2,u.w,u.z1]

theorem denominator_ne (b : Base K) (u : UnitOpen b) :
    denominator b≠0 := by
  simp [denominator,sourceDen_ne_zero b u,graphDen_ne b u]

theorem rowScale_ne (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    rowScale b i≠0 := by
  fin_cases i <;> simp [rowScale,k,u.w,u.A1,u.k,u.wz,u.z2,u.G,u.T]

theorem colScale_ne (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    colScale b i≠0 := by
  fin_cases i <;> simp [colScale,k,u.A,u.A1,u.k]

theorem rowScale_flip (b : Base K) : rowScale (flip b)=rowScale b := rfl
theorem colScale_flip (b : Base K) : colScale (flip b)=colScale b := rfl
theorem denominator_flip (b : Base K) :
    denominator (flip b)= -denominator b := by
  rw [denominator,sourceDen_flip]
  change 8*(-sourceDen b)*graphDen b= -(8*sourceDen b*graphDen b)
  ring


end Brent.Paper2.Nonlinear.DonorPolynomial
