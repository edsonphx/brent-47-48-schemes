import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! Compact homogeneous graph identities.  Keeping the two pencil axes and
the discriminant scalar independent avoids expanding the physical expressions
`A-T`, `T+1` and `4*T` repeatedly in a determinant certificate. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace Brent.Paper2.Nonlinear.HomogeneousGraphParity
variable {K : Type*} [CommRing K]

def scale (A B t : K) : K := B^2+A*t^2
def base (A B u z : K) : K := B^2*z*(z+2)-A*u
def reflected (t u z : K) : K := t^2*z*(z+2)+u
def graph (A B t u z w : K) : K := base A B u z+scale A B t*w*(z+2)
def lower (A B u z w : K) : K := base A B u z+B^2*w*(z+2)
def firstAxis (B t x y : K) : K := B*x+t*y
def secondAxis (A B t x y : K) : K := A*t*x-B*y
def polar (A B t x y : K) : K := x*secondAxis A B t x y-y*firstAxis B t x y

def quadric (A B t : K) (v g : Fin 4 → K) : K :=
  A*t*g 0*g 2*v 1*v 3+
  B*(g 0*g 3*v 1*v 2+g 1*g 2*v 0*v 3)-t*g 1*g 3*v 0*v 2

def cubic (A B t u x y : K) (v g : Fin 4 → K) : K :=
  let P:=firstAxis B t x y
  let Q:=secondAxis A B t x y
  let R:=polar A B t x y
  let S:=scale A B t
  A*u*(P*Q^2*g 0*v 1*v 2*v 3+P^2*Q*g 1*v 0*v 2*v 3+
    S*x*y^2*g 2*v 0*v 1*v 3+S*x^2*y*g 3*v 0*v 1*v 2)+
  2*S*(P*Q*g 0*g 1*v 2*v 3+x*y*g 2*g 3*v 0*v 1)+
  2*B*R*(A*t*g 0*g 2*v 1*v 3+B*g 1*g 2*v 0*v 3)+
  2*S*t*x*y*(A*g 0*g 2*v 1*v 3+g 1*g 3*v 0*v 2)+
  S*y*g 0*g 1*g 2*v 3+S*x*g 0*g 1*g 3*v 2+
  Q*g 0*g 2*g 3*v 1+P*g 1*g 2*g 3*v 0

def donorWeight (A B t u z w : K) : Fin 4 → K :=
  ![graph A B t u z w,1,(w+z)*(z+2),w*(z+2)]

def donorGraph (A B t u z w x y : K) : Fin 4 → K :=
  ![-A*w*B*x*reflected t u z+t*(w+z)*y*base A B u z,
    -A*w*t*x+B*(w+z)*y,
    A*z*x*(t^2*w*(z+2)-u)-z*B*t*(w+z)*(z+2)*y,
    A*w*z*B*t*(z+2)*x-z*lower A B u z w*y]

def receiverWeight (A B t u z w : K) : Fin 4 → K :=
  ![z,z*graph A B t u z w,w,w+z]

def receiverGraph (A B t u z w x y : K) : Fin 4 → K :=
  ![x*(w+z)*(z+2)*B+y*t*(z+2)*w,
    -x*t*(w+z)*(z+2)*A*base A B u z-y*reflected t u z*(z+2)*w*A*B,
    x*lower A B u z w+y*t*(z+2)*w*B,
    -x*t*(w+z)*(z+2)*A*B-y*A*(t^2*w*(z+2)-u)]

theorem donor_quadric (A B t u z w x y : K) :
    quadric A B t (donorWeight A B t u z w) (donorGraph A B t u z w x y)=0 := by
  dsimp [quadric,donorWeight,donorGraph,graph,base,reflected,lower,scale]
  ring

theorem donor_cubic (A B t u z w x y : K) :
    cubic A B t u x y (donorWeight A B t u z w) (donorGraph A B t u z w x y)=0 := by
  dsimp [cubic,donorWeight,donorGraph,graph,base,reflected,lower,scale,
    firstAxis,secondAxis,polar]
  ring

theorem receiver_quadric (A B t u z w x y : K) :
    quadric A B t (receiverWeight A B t u z w) (receiverGraph A B t u z w x y)=0 := by
  dsimp [quadric,receiverWeight,receiverGraph,graph,base,reflected,lower,scale]
  ring

theorem receiver_cubic (A B t u z w x y : K) :
    cubic A B t u x y (receiverWeight A B t u z w) (receiverGraph A B t u z w x y)=0 := by
  dsimp [cubic,receiverWeight,receiverGraph,graph,base,reflected,lower,scale,
    firstAxis,secondAxis,polar]
  ring

end Brent.Paper2.Nonlinear.HomogeneousGraphParity
