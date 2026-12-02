import Mathlib.Algebra.Field.Defs

/-! Original scalar graph coordinates, separated from their certificates. -/
namespace Brent.Paper2.ActualGraph
variable {F : Type*} [Field F]

def q (A T : F) : F := (A+T)^2
def κbase (A T : F) : F := (A+1)*(A+T^2)
def pencil (T z : F) : F := ((T+1)*z+2*T)*((T+1)*z+2)

def g1 (A T z y : F) : F :=
  q A T*q A T*z*pencil T z-4*T*κbase A T*q A T*z*y*(z+2)

def g0 (A T z y : F) : F :=
  4*T*κbase A T*q A T*z*y*(z+2)-16*A*T*T*κbase A T*y*y*(z+2)

def cgraph (A T z y : F) : F := -g0 A T z y/g1 A T z y

end Brent.Paper2.ActualGraph
