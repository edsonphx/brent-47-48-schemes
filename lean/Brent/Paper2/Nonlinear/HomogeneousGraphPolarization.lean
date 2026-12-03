import Brent.Paper2.Nonlinear.GraphPolynomialPolarization

/-! The diagonal correction between the original donor and receiving graph
planes has a small directional determinant certificate. Its quadratic
coefficient vanishes identically, and its cubic coefficient factors through
the original denominator-cleared boundary ratio. No division or open-chart
assumption is used. -/
namespace Brent.Paper2.Nonlinear.HomogeneousGraphPolarization
open HomogeneousGraphParity GraphPolynomialPolarization
variable {K : Type*} [CommRing K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def weights (A B t u z w : K) (i : Fin 4) : K :=
  receiverWeight A B t u z w i*donorWeight A B t u z w i

def diagonal (A B t u z w x y : K) (i : Fin 4) : K :=
  receiverWeight A B t u z w i*donorGraph A B t u z w x y i

def correction (A B t u z w : K) (i : Fin 4) : K :=
  receiverWeight A B t u z w i*donorGraph A B t u z w 1 0 i-
    donorWeight A B t u z w i*receiverGraph A B t u z w 1 0 i

def entry00 (A B u z w : K) : K := -lower A B u z w*(w+z)
def entry11 (A t u z w : K) : K := -A*(t^2*w*(z+2)-u)*w
def entry10 (B t z w : K) : K := -B*t*(z+2)*w*(w+z)

def traceNumerator (A B t u z w : K) : K :=
  entry00 A B u z w+entry11 A t u z w

def determinantNumerator (A B t u z w : K) : K :=
  entry00 A B u z w*entry11 A t u z w-A*(entry10 B t z w)^2

def reflectionNumerator (A B t u z w : K) : K :=
  4*determinantNumerator A B t u z w*(z+1)^2-
    (traceNumerator A B t u z w)^2*z*(z+2)

def boundaryNumerator (A B t u z w : K) : K :=
  let h := traceNumerator A B t u z w
  let d := determinantNumerator A B t u z w
  let F := reflectionNumerator A B t u z w
  let a := F-2*d*(z+1)*(z+2)
  let b := h*z*(z+2)
  2*(-(a*entry00 A B u z w+b*d))*(z+1)+z*h*(a+b*entry11 A t u z w)

def boundaryDenominator (A B t u z w : K) : K :=
  let h := traceNumerator A B t u z w
  let d := determinantNumerator A B t u z w
  let F := reflectionNumerator A B t u z w
  let l := (z+1)*(F-4*d*(z+1)*(z+2))+z^2*h^2*(z+2)
  A*entry10 B t z w*(l+F*(z+1))

-- Both original graph expressions lie in this same two-coordinate plane.
-- Keep its coordinates independent until the universal polar identities have
-- been certified, so the physical polynomials are never expanded in them.
private def plane (A B t p q : K) : Fin 4 → K :=
  ![B*p-t*q,-A*t*p-B*q,p,q]

private theorem weights_factor (A B t u z w : K) :
    weights A B t u z w =
      ![z*graph A B t u z w,z*graph A B t u z w,
        w*(w+z)*(z+2),w*(w+z)*(z+2)] := by
  funext i
  fin_cases i <;> simp [weights,receiverWeight,donorWeight] <;> ring

private theorem diagonal_factor (A B t u z w x y : K) :
    diagonal A B t u z w x y = plane A B t
      (z*(-entry11 A t u z w*x+entry10 B t z w*y))
      (z*(-A*entry10 B t z w*x+entry00 A B u z w*y)) := by
  funext i
  fin_cases i <;>
    simp [diagonal,plane,receiverWeight,donorGraph,entry00,entry11,entry10,
      graph,base,reflected,lower,scale] <;> ring

private theorem correction_factor (A B t u z w : K) :
    correction A B t u z w = plane A B t
      ((z+2)*entry00 A B u z w-z*entry11 A t u z w)
      (-2*A*(z+1)*entry10 B t z w) := by
  funext i
  fin_cases i <;>
    simp [correction,plane,receiverWeight,donorWeight,donorGraph,receiverGraph,
      entry00,entry11,entry10,graph,base,reflected,lower,scale] <;> ring

private theorem plane_quadric_polar (A B t v r p q e f : K) :
    quadricPolar A B t ![v,v,r,r] (plane A B t p q) (plane A B t e f)=0 := by
  dsimp [quadricPolar,plane]
  ring

private theorem plane_cubic_polar (A B t u v r x y p q e f : K) :
    cubicPolar A B t u x y ![v,v,r,r] (plane A B t p q) (plane A B t e f)=
    let c := -B*t*r
    let m := r*(A*t^2-B^2)-v
    let Q := -A*c*x^2+m*x*y+c*y^2
    let H := A*c*p^2+m*p*q-c*q^2
    let Hp := A*c*(2*p*e)+m*(e*q+p*f)-c*(2*q*f)
    scale A B t*(Hp*(y*p+x*q+2*Q)+(H-A*u*v*r*Q)*(y*e+x*f)) := by
  dsimp [cubicPolar,plane,scale,firstAxis,secondAxis,polar]
  ring

private theorem entry10_factor (B t z w : K) :
    -B*t*(w*(w+z)*(z+2))=entry10 B t z w := by
  unfold entry10
  ring

private theorem entry_difference (A B t u z w : K) :
    (w*(w+z)*(z+2))*(A*t^2-B^2)-z*graph A B t u z w=
      entry00 A B u z w-entry11 A t u z w := by
  dsimp [entry00,entry11,graph,lower,base,scale]
  ring

private theorem weighted_determinant (A B t u z w : K) :
    A*u*(z*graph A B t u z w)*(w*(w+z)*(z+2))=
      -(z*(z+2)*determinantNumerator A B t u z w) := by
  dsimp [determinantNumerator,entry00,entry11,entry10,graph,lower,base,scale]
  ring

private def coreBoundaryNumerator (A a c d z : K) : K :=
  let h := a+d
  let D := a*d-A*c^2
  let F := 4*D*(z+1)^2-h^2*z*(z+2)
  let f := F-2*D*(z+1)*(z+2)
  let b := h*z*(z+2)
  2*(-(f*a+b*D))*(z+1)+z*h*(f+b*d)

private def coreBoundaryDenominator (A a c d z : K) : K :=
  let h := a+d
  let D := a*d-A*c^2
  let F := 4*D*(z+1)^2-h^2*z*(z+2)
  let l := (z+1)*(F-4*D*(z+1)*(z+2))+z^2*h^2*(z+2)
  A*c*(l+F*(z+1))

private theorem core_polar_factor (A a c d z x y : K) :
    let p := z*(-d*x+c*y)
    let q := z*(-A*c*x+a*y)
    let e := (z+2)*a-z*d
    let f := -2*A*(z+1)*c
    let Q := -A*c*x^2+(a-d)*x*y+c*y^2
    let H := A*c*p^2+(a-d)*p*q-c*q^2
    let Hp := A*c*(2*p*e)+(a-d)*(e*q+p*f)-c*(2*q*f)
    Hp*(y*p+x*q+2*Q)+(H+z*(z+2)*(a*d-A*c^2)*Q)*(y*e+x*f)=
      (coreBoundaryDenominator A a c d z*x+coreBoundaryNumerator A a c d z*y)*Q := by
  dsimp [coreBoundaryNumerator,coreBoundaryDenominator]
  ring

/-- The correction is tangent to the graph quadric along every donor
direction, before the boundary ratio is selected. -/
theorem quadric_polar_zero (A B t u z w x y : K) :
    quadricPolar A B t (weights A B t u z w)
      (diagonal A B t u z w x y) (correction A B t u z w)=0 := by
  rw [weights_factor,diagonal_factor,correction_factor]
  exact plane_quadric_polar _ _ _ _ _ _ _ _ _

/-- The remaining directional coefficient contains the original linear
boundary relation. The pencil coordinates remain independent, so the large
boundary numerators are never substituted into cubic cofactors. -/
theorem cubic_polar_factor (A B t u z w x y : K) :
    cubicPolar A B t u x y (weights A B t u z w)
      (diagonal A B t u z w x y) (correction A B t u z w)=
    scale A B t*(boundaryDenominator A B t u z w*x+
      boundaryNumerator A B t u z w*y)*
      (-A*entry10 B t z w*x^2+
        (entry00 A B u z w-entry11 A t u z w)*x*y+entry10 B t z w*y^2) := by
  rw [weights_factor,diagonal_factor,correction_factor,plane_cubic_polar]
  dsimp only
  rw [entry10_factor,entry_difference,weighted_determinant]
  have h := core_polar_factor A (entry00 A B u z w) (entry10 B t z w)
    (entry11 A t u z w) z x y
  dsimp only at h
  simpa only [boundaryNumerator,boundaryDenominator,reflectionNumerator,
    traceNumerator,determinantNumerator,coreBoundaryNumerator,
    coreBoundaryDenominator,neg_mul,sub_neg_eq_add,mul_assoc] using
    congrArg (fun v : K => scale A B t*v) h

/-- The actual denominator-cleared boundary direction kills the cubic
coefficient over every commutative ring, including singular specializations. -/
theorem cubic_polar_at_boundary (A B t u z w : K) :
    cubicPolar A B t u
      (-boundaryNumerator A B t u z w) (boundaryDenominator A B t u z w)
      (weights A B t u z w)
      (diagonal A B t u z w
        (-boundaryNumerator A B t u z w) (boundaryDenominator A B t u z w))
      (correction A B t u z w)=0 := by
  rw [cubic_polar_factor]
  have h : boundaryDenominator A B t u z w*(-boundaryNumerator A B t u z w)+
      boundaryNumerator A B t u z w*boundaryDenominator A B t u z w=0 := by ring
  rw [h,mul_zero,zero_mul]

end Brent.Paper2.Nonlinear.HomogeneousGraphPolarization
