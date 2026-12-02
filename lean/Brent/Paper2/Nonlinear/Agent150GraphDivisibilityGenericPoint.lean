import Brent.Paper2.Nonlinear.Agent150GraphDivisibilityChart

/-! Generic-point coefficient extraction for the actual five-term
matrix remainder. The only outstanding geometric task is to bind
the C161 transported point to the generic slope field and prove its
physical open conditions there. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent150GraphDivisibility
open Polynomial PhysicalSource GraphReflection Agent70GraphAxisCertificate
open ActualCrossReduction
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable {E : Type*} [Field E] [CharZero E] [DecidableEq E]

def coeffEmbedding (g : SlopeField K →+* E) : K →+* E :=
  g.comp ((algebraMap (Polynomial K) (SlopeField K)).comp Polynomial.C)
def slopeX (g : SlopeField K →+* E) : E :=
  g (algebraMap (Polynomial K) (SlopeField K) Polynomial.X)
def liftedCoord (b : GraphBase K) (l : K)
    (g : SlopeField K →+* E) (t : E) : E :=
  coeffEmbedding g (coord0 b l)+
    coeffEmbedding g (coordA b l)*(slopeX g*t)+
    coeffEmbedding g (coordT b l)*t

/-- A single evaluation at a genuine generic slope root suffices.
The pullback coefficients below are the full affine quadratic, not
a pointwise-to-ideal-membership assertion. -/
theorem scalarFive_zero_at_slope (b : GraphBase K) (u : GraphOpen b)
    {l m : K} (hne : l≠m) (g : SlopeField K →+* E) (t : E)
    (hroot :
      g (algebraMap (Polynomial K) (SlopeField K) (slopeA b.z))+
      g (algebraMap (Polynomial K) (SlopeField K)
        (slopeB b.z (gauge b).h (gauge b).d))*t+
      g (algebraMap (Polynomial K) (SlopeField K)
        (slopeC b.z (gauge b).h (gauge b).d))*t^2=0)
    (p : Fin 5 → K)
    (hzero : evalScalarFive (fun k => coeffEmbedding g (p k))
      (liftedCoord b l g t) (liftedCoord b m g t)=0) : p=0 := by
  let f := algebraMap (Polynomial K) (SlopeField K)
  let φ := coeffEmbedding g
  let x := slopeX g
  let c0 := coord0 b l
  let ca := coordA b l
  let ct := coordT b l
  let d0 := coord0 b m
  let da := coordA b m
  let dt := coordT b m
  let P0 := p 0*c0+p 1*d0+p 2*c0^2+p 3*c0*d0+p 4*d0^2
  let P1 := p 0*ca+p 1*da+2*p 2*c0*ca+p 3*(c0*da+ca*d0)+2*p 4*d0*da
  let P2 := p 0*ct+p 1*dt+2*p 2*c0*ct+p 3*(c0*dt+ct*d0)+2*p 4*d0*dt
  let P3 := p 2*ca^2+p 3*ca*da+p 4*da^2
  let P4 := 2*p 2*ca*ct+p 3*(ca*dt+ct*da)+2*p 4*da*dt
  let P5 := p 2*ct^2+p 3*ct*dt+p 4*dt^2
  let c := φ c0+φ ca*(x*t)+φ ct*t
  let d := φ d0+φ da*(x*t)+φ dt*t
  change φ (p 0)*c+φ (p 1)*d+φ (p 2)*c^2+
    φ (p 3)*c*d+φ (p 4)*d^2=0 at hzero
  dsimp only [c,d] at hzero
  have hP' : φ P0+(φ P1*x+φ P2)*t+
      (φ P3*x^2+φ P4*x+φ P5)*t^2=0 := by
    dsimp only [P0,P1,P2,P3,P4,P5]
    simp only [map_add,map_mul,map_pow,map_ofNat]
    linear_combination hzero
  have hP : g (f (Polynomial.C P0))+g (f (Polynomial.C P1*Polynomial.X+Polynomial.C P2))*t+
      g (f (Polynomial.C P3*Polynomial.X^2+Polynomial.C P4*Polynomial.X+Polynomial.C P5))*t^2=0 := by
    simp only [map_add,map_mul,map_pow]
    change φ P0+(φ P1*x+φ P2)*t+
      (φ P3*x^2+φ P4*x+φ P5)*t^2=0
    exact hP'
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ :=
    quadratic_coefficients_zero b.z (gauge b).h (gauge b).d
      u.physical.z u.physical.z1 u.physical.z2 (physical_d_ne b u)
      g t hroot P0 P1 P2 P3 P4 P5 hP
  apply scalarFive_zero_of_plane_zero b u hne p
  intro a s
  rw [graphCoord_affine b l a s,graphCoord_affine b m a s]
  change p 0*(c0+ca*a+ct*s)+p 1*(d0+da*a+dt*s)+
    p 2*(c0+ca*a+ct*s)^2+p 3*(c0+ca*a+ct*s)*(d0+da*a+dt*s)+
    p 4*(d0+da*a+dt*s)^2=0
  dsimp only [P0,P1,P2,P3,P4,P5] at e0 e1 e2 e3 e4 e5
  linear_combination e0+a*e1+s*e2+a^2*e3+a*s*e4+s^2*e5

/-- Exact generic-point descent for the original five matrices,
with no graph symmetry, pure-axis zero or rank assumption. -/
theorem fiveMatrices_zero_at_slope (b : GraphBase K) (u : GraphOpen b)
    {l m : K} (hne : l≠m) (g : SlopeField K →+* E) (t : E)
    (hroot :
      g (algebraMap (Polynomial K) (SlopeField K) (slopeA b.z))+
      g (algebraMap (Polynomial K) (SlopeField K)
        (slopeB b.z (gauge b).h (gauge b).d))*t+
      g (algebraMap (Polynomial K) (SlopeField K)
        (slopeC b.z (gauge b).h (gauge b).d))*t^2=0)
    (M : Fin 5 → M8 (K:=K))
    (hz : evalFive (fun k => (M k).map (coeffEmbedding g))
      (liftedCoord b l g t) (liftedCoord b m g t)=0) :
    M=0 := by
  funext k
  ext i j
  have hs := congrArg (fun N : M8 (K:=E) => N i j) hz
  have hs' : evalScalarFive (fun r => coeffEmbedding g (M r i j))
      (liftedCoord b l g t) (liftedCoord b m g t)=0 := by
    simp [evalFive,CrossCoefficient.mon,Fin.sum_univ_succ,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,evalScalarFive] at hs ⊢
    linear_combination hs
  have hp := scalarFive_zero_at_slope b u hne g t hroot (fun r => M r i j) hs'
  simpa using congrFun hp k

end
end Brent.Paper2.Nonlinear.Receiving.Agent150GraphDivisibility
