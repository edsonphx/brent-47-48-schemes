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

/-- The correction is tangent to the graph quadric along every donor
direction, before the boundary ratio is selected. -/
theorem quadric_polar_zero (A B t u z w x y : K) :
    quadricPolar A B t (weights A B t u z w)
      (diagonal A B t u z w x y) (correction A B t u z w)=0 := by
  dsimp [quadricPolar,weights,diagonal,correction,donorWeight,donorGraph,
    receiverWeight,receiverGraph,graph,base,reflected,lower,scale]
  ring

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
  dsimp [cubicPolar,weights,diagonal,correction,donorWeight,donorGraph,
    receiverWeight,receiverGraph,boundaryNumerator,boundaryDenominator,
    reflectionNumerator,traceNumerator,determinantNumerator,
    entry00,entry11,entry10,graph,base,reflected,lower,scale,
    firstAxis,secondAxis,polar]
  ring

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
