import Brent.Paper2.Nonlinear.GraphReflectionPolynomials

/-! The original polynomial numerator of the graph ruling direction. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingGraphNumerator
open PhysicalSource GraphReflection
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def jNumer (b : Base K) : M2 (K:=K) := !![0,b.A;-1,0]
def aNumer (b : Base K) := -4*dn b*hn b*(b.z+1)
def bNumer (b : Base K) := 4*dn b*(b.z+1)^2-hn b*hn b*b.z^2
def tgNumer (b : Base K) : M2 (K:=K) :=
  jNumer b*(aNumer b • (1 : M2)+bNumer b • BN b)
def tgDen (b : Base K) := b.A*denB b*F b

def b0 (p : Base K) := -(tgNumer p 1 1)
def b1 (p : Base K) := tgNumer p 1 0

end Brent.Paper2.Nonlinear.Receiving.RulingGraphNumerator
