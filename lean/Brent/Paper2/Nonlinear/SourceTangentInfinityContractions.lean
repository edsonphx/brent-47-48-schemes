import Brent.Paper2.Nonlinear.SourceTangentInfinityGraph
import Brent.Paper2.Nonlinear.SourceTangentBoundaryWedgeData

/-! The two scalar source contractions at the fixed receiving reference.
Both identities use the original physical source and graph entries. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtInfinity
open PhysicalSource GraphReflection DonorDivisionBoundary SourceTangentAtZero
open SourceTangentBoundaryWedge EtaPolynomialFactorization
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def bracketScale (b : Base K) : K :=
  b.s*b.r^2*(b.T-1)*(b.A+b.T)*k b*(b.T+1)/
    (128*b.T^2*b.z*(b.z+1)*G b*b.w)

theorem polynomial_source_contraction (b : Base K) (u : UnitOpen b) :
    (∑ i : Fin 4, ∑ j : Fin 4, wedgeValue b i j*H (flip b) 0 i j)=
      -b.s*b.r^2*(b.T-1)*(b.T+1)*b.A*(b.A+b.T)*k b/
        (32*b.T*(b.z+1)) := by
  have hs := sourceDen_ne_zero b u
  have hd : sourceDen (flip b) = -sourceDen b := by
    simp [sourceDen,PhysicalSource.flip,k]
    ring
  simp only [H,hd]
  simp [wedgeValue,wedgeScale,cross23,cross32,q0,q1,q2,q3,
    j5,j6,j12,j13,Hpoly,H0,PhysicalSource.flip,Matrix.smul_apply,
    smul_eq_mul,Fin.sum_univ_succ,k]
  field_simp [u.A,u.T,u.A1,u.k,u.sr,u.sr1,u.z,u.z1,hs]
  simp only [sourceDen,k]
  ring

theorem diagonal_source_contraction (b : Base K) (u : UnitOpen b) :
    (∑ i : Fin 4, wedgeValue b i i*Eprime (flip b) 0 i)=
      bracketScale b*(b.z+2)*(-hn b*W b+4*b.A*b.T*b.w*G b) := by
  have he (i : Fin 4) : Eprime (flip b) 0 i=Eprime b 0 i := rfl
  simp only [he]
  simp [wedgeValue,wedgeScale,cross23,cross32,q0,q1,q2,q3,j5,j6,j12,j13,
    bracketScale,Eprime,Eraw,pair,reflectScale,PhysicalSource.flip,
    Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,k]
  field_simp [u.A,u.T,u.A1,u.k,u.sr,u.sr1,u.z,u.z1,u.z2,u.w,u.wz,u.G]
  simp [hn,tr,BN,PhysicalSource.L,G,G0,k,f,W] <;> ring

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtInfinity
