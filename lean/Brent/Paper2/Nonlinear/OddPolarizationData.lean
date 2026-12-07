import Brent.Paper2.Nonlinear.ActualNumerators

/-! The original odd receiving pair and its bracket polarization.
These definitions are shared before the marked closure theorems. -/
namespace Brent.Paper2.Nonlinear.Receiving.LeftScalar3
open PhysicalSource ActualNumerators
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def receiverPart (s : Source F) (h : Fin 2) : M8 :=
  R s.base.physical (oddIndex h)

def bracket (J A B : M8 (K:=F)) : M8 :=
  A*J*B-B*J*A

def polar (J : M8 (K:=F)) (A B : Fin 2 → M8 (K:=F)) : M8 :=
  bracket J (A 0) (B 1)+bracket J (B 0) (A 1)

end
end Brent.Paper2.Nonlinear.Receiving.LeftScalar3
