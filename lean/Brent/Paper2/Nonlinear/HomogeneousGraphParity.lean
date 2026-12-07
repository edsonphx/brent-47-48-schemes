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

private theorem donor_quadric_group (A B t G z w r b a l m : K) :
    quadric A B t ![G,1,(w+z)*r,w*r] ![b,a,-z*l,z*m] =
      z*r*(b*(-A*t*w*l+B*(w+z)*m)+G*a*(-B*w*l-t*(w+z)*m)) := by
  dsimp [quadric]
  ring

private theorem donor_quadric_cancel (G U a b z r c : K) :
    z*r*(b*(-(G+U)*a-U*c)+G*a*b) = -U*r*z*(a+c)*b := by
  ring

/-- The donor quadratic form factors through the defining linear coordinate
relation. The auxiliary scalar and chart scale remain independent. -/
theorem donor_quadric_factor (A B t U z w r x y a : K) :
    quadric A B t
      ![B^2*z*r-U+(B^2+A*t^2)*w*r,1,(w+z)*r,w*r]
      ![B*t*z*r*a-U*(B*w*x+t*(w+z)*y), a,
        -z*(t*r*a+U*x), z*(-B*r*a+U*y)] =
    -U*r*z*(a+A*t*w*x-B*(w+z)*y)*
      (B*t*z*r*a-U*(B*w*x+t*(w+z)*y)) := by
  rw [donor_quadric_group]
  have hl : -A*t*w*(t*r*a+U*x)+B*(w+z)*(-B*r*a+U*y) =
      -((B^2*z*r-U+(B^2+A*t^2)*w*r)+U)*a-U*(A*t*w*x-B*(w+z)*y) := by ring
  have hr : -B*w*(t*r*a+U*x)-t*(w+z)*(-B*r*a+U*y) =
      B*t*z*r*a-U*(B*w*x+t*(w+z)*y) := by ring
  rw [hl,hr,donor_quadric_cancel]
  congr 2
  ring

private theorem receiver_quadric_group (A B t G z w a b l m : K) :
    quadric A B t ![z,z*G,w,w+z] ![a,b,l,m] =
      z*(a*G*(A*t*(w+z)*l+B*w*m)+b*(B*(w+z)*l-t*w*m)) := by
  dsimp [quadric]
  ring

private theorem receiver_quadric_cancel (G U a c z r h : K) :
    z*(a*(r*G-U)*(-c)+(r*c)*(G*a-U*h)) =
      -U*z*(r*h-a)*c := by ring

/-- The receiving quadratic form has the same linear-coordinate reduction,
without division or a nonvanishing assumption. -/
theorem receiver_quadric_factor (A B t U z w r x y a : K) :
    quadric A B t
      ![z,z*(B^2*z*r-U+(B^2+A*t^2)*w*r),w,w+z]
      ![a,-A*B*t*z*r*a+U*r*(A*t*(w+z)*x-B*w*y),
        B*a-U*x,-A*t*a+U*y] =
    -U*z*(r*(B*(w+z)*x+t*w*y)-a)*
      (-A*B*t*z*a+U*(A*t*(w+z)*x-B*w*y)) := by
  rw [receiver_quadric_group]
  have hl : A*t*(w+z)*(B*a-U*x)+B*w*(-A*t*a+U*y) =
      -(-A*B*t*z*a+U*(A*t*(w+z)*x-B*w*y)) := by ring
  have hr : B*(w+z)*(B*a-U*x)-t*w*(-A*t*a+U*y) =
      (B^2*(w+z)+A*t^2*w)*a-U*(B*(w+z)*x+t*w*y) := by ring
  have hb : -A*B*t*z*r*a+U*r*(A*t*(w+z)*x-B*w*y) =
      r*(-A*B*t*z*a+U*(A*t*(w+z)*x-B*w*y)) := by ring
  have hg : B^2*z*r-U+(B^2+A*t^2)*w*r =
      r*(B^2*(w+z)+A*t^2*w)-U := by ring
  rw [hl,hr,hb,hg,receiver_quadric_cancel]

/-- The original donor coordinates in a form linear in the distinguished
coordinate. This is an identity of the existing physical formulas. -/
theorem donor_graph_normal_form (A B t u z w x y : K) :
    let U := A*u
    let r := z+2
    let a := -A*w*t*x+B*(w+z)*y
    donorGraph A B t u z w x y =
      ![B*t*z*r*a-U*(B*w*x+t*(w+z)*y), a,
        -z*(t*r*a+U*x), z*(-B*r*a+U*y)] := by
  dsimp [donorGraph,reflected,base,lower]
  apply congrArg₂ Matrix.vecCons
  · ring
  · apply congrArg₂ Matrix.vecCons
    · ring
    · apply congrArg₂ Matrix.vecCons
      · ring
      · apply congrArg₂ Matrix.vecCons
        · ring
        · rfl

/-- The corresponding exact normal form for the original receiving
coordinates, with the original source coefficients retained. -/
theorem receiver_graph_normal_form (A B t u z w x y : K) :
    let U := A*u
    let r := z+2
    let a := r*(B*(w+z)*x+t*w*y)
    receiverGraph A B t u z w x y =
      ![a,-A*B*t*z*r*a+U*r*(A*t*(w+z)*x-B*w*y),
        B*a-U*x,-A*t*a+U*y] := by
  dsimp [receiverGraph,reflected,base,lower]
  apply congrArg₂ Matrix.vecCons
  · ring
  · apply congrArg₂ Matrix.vecCons
    · ring
    · apply congrArg₂ Matrix.vecCons
      · ring
      · apply congrArg₂ Matrix.vecCons
        · ring
        · rfl

/-- The donor cubic with an independent chart scale has an exact square
residual. The physical scale `r = z + 2` kills its remaining linear factor. -/
theorem donor_cubic_factor (A B t u z w r x y : K) :
    let S := B^2+A*t^2
    let U := A*u
    let a := -A*w*t*x+B*(w+z)*y
    let v : Fin 4 → K := ![B^2*z*r-U+S*w*r,1,(w+z)*r,w*r]
    let g : Fin 4 → K :=
      ![B*t*z*r*a-U*(B*w*x+t*(w+z)*y), a,
        -z*(t*r*a+U*x), z*(-B*r*a+U*y)]
    cubic A B t u x y v g =
      U*S*(z+2-r)*(-r*a*(B*(w+z)*x+t*w*y)+U*z*x*y)^2 := by
  dsimp [cubic, firstAxis, secondAxis, polar, scale]
  ring


/-- The receiving cubic has the same square residual as the donor cubic.
No division or restriction on the coefficient ring is used. -/
theorem receiver_cubic_factor (A B t u z w r x y : K) :
    let S := B^2+A*t^2
    let U := A*u
    let a := r*(B*(w+z)*x+t*w*y)
    let v : Fin 4 → K := ![z,z*(B^2*z*r-U+S*w*r),w,w+z]
    let g : Fin 4 → K :=
      ![a,-A*B*t*z*r*a+U*r*(A*t*(w+z)*x-B*w*y),
        B*a-U*x,-A*t*a+U*y]
    cubic A B t u x y v g =
      U*S*(z+2-r)*(-r*(-A*w*t*x+B*(w+z)*y)*
        (B*(w+z)*x+t*w*y)+U*z*x*y)^2 := by
  dsimp [cubic, firstAxis, secondAxis, polar, scale]
  ring


theorem donor_quadric (A B t u z w x y : K) :
    quadric A B t (donorWeight A B t u z w) (donorGraph A B t u z w x y)=0 := by
  let U := A*u
  let r := z+2
  let a := -A*w*t*x+B*(w+z)*y
  have hv : donorWeight A B t u z w =
      ![B^2*z*r-U+(B^2+A*t^2)*w*r,1,(w+z)*r,w*r] := rfl
  have hg := donor_graph_normal_form A B t u z w x y
  have he : a+A*t*w*x-B*(w+z)*y=0 := by dsimp [a]; ring
  rw [hv,hg,donor_quadric_factor,he,mul_zero,zero_mul]

theorem donor_cubic (A B t u z w x y : K) :
    cubic A B t u x y (donorWeight A B t u z w) (donorGraph A B t u z w x y)=0 := by
  rw [donor_graph_normal_form]
  have h := donor_cubic_factor A B t u z w (z+2) x y
  dsimp only at h
  simpa only [sub_self,mul_zero,zero_mul] using h

theorem receiver_quadric (A B t u z w x y : K) :
    quadric A B t (receiverWeight A B t u z w) (receiverGraph A B t u z w x y)=0 := by
  let U := A*u
  let r := z+2
  let a := r*(B*(w+z)*x+t*w*y)
  have hv : receiverWeight A B t u z w =
      ![z,z*(B^2*z*r-U+(B^2+A*t^2)*w*r),w,w+z] := rfl
  have hg := receiver_graph_normal_form A B t u z w x y
  rw [hv,hg,receiver_quadric_factor]
  change -U*z*(a-a)*_=0
  rw [sub_self,mul_zero,zero_mul]

theorem receiver_cubic (A B t u z w x y : K) :
    cubic A B t u x y (receiverWeight A B t u z w) (receiverGraph A B t u z w x y)=0 := by
  rw [receiver_graph_normal_form]
  have h := receiver_cubic_factor A B t u z w (z+2) x y
  dsimp only at h
  simpa only [sub_self,mul_zero,zero_mul] using h

end Brent.Paper2.Nonlinear.HomogeneousGraphParity
