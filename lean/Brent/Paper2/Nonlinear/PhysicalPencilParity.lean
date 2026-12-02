import Brent.Paper2.Nonlinear.EvenPencilParity
import Brent.Paper2.Nonlinear.HomogeneousGraphParity
import Brent.Paper2.Nonlinear.DonorPolynomialData

/-! Physical graph relations for the factored determinant parity certificate.
No nonvanishing conditions are needed: all expressions are polynomial in the
original physical coordinates. -/
namespace Brent.Paper2.Nonlinear.PhysicalPencilParity

open PhysicalSource DonorPolynomial EvenPencilParity
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem graph_scalar (b : Base K) :
    G b=HomogeneousGraphParity.graph b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w := by
  simp [HomogeneousGraphParity.graph,HomogeneousGraphParity.base,
    HomogeneousGraphParity.scale,G,G0,k]
  ring

private theorem reflected_scalar (b : Base K) :
    f b=HomogeneousGraphParity.reflected (b.T+1) (4*b.T) b.z := by
  simp [HomogeneousGraphParity.reflected,f]
  ring

private theorem base_scalar (b : Base K) :
    W b=HomogeneousGraphParity.base b.A (b.A-b.T) (4*b.T) b.z := by
  simp [HomogeneousGraphParity.base,W]
  ring

private theorem lower_scalar (b : Base K) :
    L b=HomogeneousGraphParity.lower b.A (b.A-b.T) (4*b.T) b.z b.w := by
  simp [HomogeneousGraphParity.lower,HomogeneousGraphParity.base,L]
  ring

/-- The asymmetric frame coefficient differs from the homogeneous graph
relation by an explicit multiple of the graph quadric. -/
theorem cubic_decomposition (A T x y : K) (v g : Fin 4 → K) :
    rowCubic A T x y v g=
      HomogeneousGraphParity.cubic A (A-T) (T+1) (4*T) x y v g+
        2*T*axisPolar A T x y*rowQuadric A T v g := by
  simp [rowCubic,rowQuadric,firstAxis,secondAxis,axisPolar,axisScale,
    HomogeneousGraphParity.cubic,HomogeneousGraphParity.scale,
    HomogeneousGraphParity.firstAxis,HomogeneousGraphParity.secondAxis,
    HomogeneousGraphParity.polar]
  ring

def donorWeight (b : Base K) : Fin 4 → K :=
  ![G b,1,(b.w+b.z)*(b.z+2),b.w*(b.z+2)]

def donorGraph (b : Base K) (x y : K) : Fin 4 → K :=
  let A:=b.A; let T:=b.T; let z:=b.z; let w:=b.w
  ![-A*w*(A-T)*x*f b+(T+1)*(w+z)*y*W b,
    -A*w*(T+1)*x+(A-T)*(w+z)*y,
    A*z*x*((T+1)^2*w*(z+2)-4*T)-z*(A-T)*(T+1)*(w+z)*(z+2)*y,
    A*w*z*(A-T)*(T+1)*(z+2)*x-z*L b*y]

theorem donorWeight_binding (b : Base K) :
    donorWeight b=HomogeneousGraphParity.donorWeight
      b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w := by
  simp only [donorWeight,HomogeneousGraphParity.donorWeight,graph_scalar]

theorem donorGraph_binding (b : Base K) (x y : K) :
    donorGraph b x y=HomogeneousGraphParity.donorGraph
      b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y := by
  simp only [donorGraph,HomogeneousGraphParity.donorGraph,
    reflected_scalar,base_scalar,lower_scalar]

theorem donor_quadric (b : Base K) (x y : K) :
    rowQuadric b.A b.T (donorWeight b) (donorGraph b x y)=0 := by
  rw [donorWeight_binding,donorGraph_binding]
  exact HomogeneousGraphParity.donor_quadric
    b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y

theorem donor_cubic (b : Base K) (x y : K) :
    rowCubic b.A b.T x y (donorWeight b) (donorGraph b x y)=0 := by
  rw [cubic_decomposition,donor_quadric,mul_zero,add_zero,
    donorWeight_binding,donorGraph_binding]
  exact HomogeneousGraphParity.donor_cubic
    b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y

theorem donor_binding (b : Base K) (x y : K) :
    x • P b 0+y • P b 1=(b.z+1) •
      weightedPencil b x y (donorWeight b) (donorGraph b x y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,smallH,rowWeight,graphPoly,weightedPencil,frameScale,
      donorWeight,donorGraph,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- The entire donor pencil has equal physical parity-block determinants. -/
theorem donor_det (b : Base K) (x y : K) :
    (x • P b 0+y • P b 1).det=(x • P (PhysicalSource.flip b) 0+y • P (PhysicalSource.flip b) 1).det := by
  have h := determinant_eq_of_rows b x y (donorWeight b) (donorGraph b x y)
    (donor_quadric b x y) (donor_cubic b x y)
  rw [donor_binding,donor_binding,Matrix.det_smul,Matrix.det_smul]
  change (b.z+1)^4*(weightedPencil b x y (donorWeight b) (donorGraph b x y)).det=
    (b.z+1)^4*(weightedPencil (PhysicalSource.flip b) x y (donorWeight b) (donorGraph b x y)).det
  rw [h]

def receiverWeight (b : Base K) : Fin 4 → K :=
  ![b.z,b.z*G b,b.w,b.w+b.z]

def receiverGraph (b : Base K) (x y : K) : Fin 4 → K :=
  let A:=b.A; let T:=b.T; let z:=b.z; let w:=b.w
  ![x*(w+z)*(z+2)*(A-T)+y*(T+1)*(z+2)*w,
    -x*(T+1)*(w+z)*(z+2)*A*W b-y*f b*(z+2)*w*A*(A-T),
    x*L b+y*(T+1)*(z+2)*w*(A-T),
    -x*(T+1)*(w+z)*(z+2)*A*(A-T)-y*A*((T+1)^2*w*(z+2)-4*T)]

theorem receiverWeight_binding (b : Base K) :
    receiverWeight b=HomogeneousGraphParity.receiverWeight
      b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w := by
  simp only [receiverWeight,HomogeneousGraphParity.receiverWeight,graph_scalar]

theorem receiverGraph_binding (b : Base K) (x y : K) :
    receiverGraph b x y=HomogeneousGraphParity.receiverGraph
      b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y := by
  simp only [receiverGraph,HomogeneousGraphParity.receiverGraph,
    reflected_scalar,base_scalar,lower_scalar]

theorem receiver_quadric (b : Base K) (x y : K) :
    rowQuadric b.A b.T (receiverWeight b) (receiverGraph b x y)=0 := by
  rw [receiverWeight_binding,receiverGraph_binding]
  exact HomogeneousGraphParity.receiver_quadric
    b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y

theorem receiver_cubic (b : Base K) (x y : K) :
    rowCubic b.A b.T x y (receiverWeight b) (receiverGraph b x y)=0 := by
  rw [cubic_decomposition,receiver_quadric,mul_zero,add_zero,
    receiverWeight_binding,receiverGraph_binding]
  exact HomogeneousGraphParity.receiver_cubic
    b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y

end Brent.Paper2.Nonlinear.PhysicalPencilParity
