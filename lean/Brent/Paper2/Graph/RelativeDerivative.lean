import Brent.Paper2.ActualGraph
import Mathlib.Algebra.Polynomial.Derivative

/-! Exact graph-fiber tangent at the actual rational relative anchor.
The two one-variable slices are polynomial identities for every z
and y, not finite samples of the derivatives. -/
namespace Brent.Paper2.Graph.RelativeDerivative
open Polynomial ActualGraph

noncomputable def g1z : Polynomial Rat :=
  147456*X^3+653312*X^2+798720*X
noncomputable def g0z : Polynomial Rat :=
  -358400*X^2-1556800*X-1680000
noncomputable def g1y : Polynomial Rat :=
  -3440640*X-21725184
noncomputable def g0y : Polynomial Rat :=
  537600*X^2+3440640*X

theorem g1z_binding (z : Rat) :
    g1z.eval z=g1 3 5 z (-5/2) := by
  norm_num [g1z,g1,q,κbase,pencil] <;> ring
theorem g0z_binding (z : Rat) :
    g0z.eval z=g0 3 5 z (-5/2) := by
  norm_num [g0z,g0,q,κbase] <;> ring
theorem g1y_binding (y : Rat) :
    g1y.eval y=g1 3 5 (-6) y := by
  norm_num [g1y,g1,q,κbase,pencil] <;> ring
theorem g0y_binding (y : Rat) :
    g0y.eval y=g0 3 5 (-6) y := by
  norm_num [g0y,g0,q,κbase] <;> ring

noncomputable def partialZ : Rat :=
  g0z.derivative.eval (-6)+cgraph 3 5 (-6) (-5/2)*g1z.derivative.eval (-6)
noncomputable def partialY : Rat :=
  g0y.derivative.eval (-5/2)+cgraph 3 5 (-6) (-5/2)*g1y.derivative.eval (-5/2)

theorem partialZ_exact : partialZ = -71590400/89 := by
  rw [partialZ,relative_c]
  norm_num [g1z,g0z,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow]
theorem partialY_exact : partialY = 189288960/89 := by
  rw [partialY,relative_c]
  norm_num [g1y,g0y,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow]

theorem partialY_nonzero : partialY≠0 := by rw [partialY_exact]; norm_num

/-- Holding the graph modulus c fixed gives exactly the archived
moving-reference derivative. -/
theorem relative_slope : -partialZ/partialY=3995/10563 := by
  rw [partialZ_exact,partialY_exact]
  norm_num

theorem tangent_unique (dz dy : Rat)
    (h : partialZ*dz+partialY*dy=0) :
    dy=(3995/10563)*dz := by
  rw [← relative_slope]
  calc
    dy = (-partialZ*dz)/partialY := by
      apply (eq_div_iff partialY_nonzero).mpr
      linarith
    _ = (-partialZ/partialY)*dz := by ring

end Brent.Paper2.Graph.RelativeDerivative
