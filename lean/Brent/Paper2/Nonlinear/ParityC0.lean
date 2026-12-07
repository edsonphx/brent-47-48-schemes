import Brent.Paper2.Nonlinear.OriginalFrames

/-! Exact factored parity coordinates from the original C151
bidirectional-data.json. Rows retain the original group order. -/
namespace Brent.Paper2.Nonlinear.OriginalFrames
variable {K : Type*} [Field K]
def parityC0 (v : Moduli K) : Matrix (Fin 8) (Fin 8) K :=
  let a := v.a; let b := v.b; let c := v.c; let r := v.r; let q := v.q
  let d := d v; let e := e v; let n := n v
  !![a*d*(-d^2+(a-2)*q*r^3)/((a-2)*e*n),-a*r^2*(-d+q*r)/(2*d*e),c/(2*(a-2)),0,-a*d*(d^2+(a-2)*q*r^3)/((a-2)*e*n),a*r^2*(d+q*r)/(2*d*e),c/(2*(a-2)),0;
a*(-d^2+(a-2)*q*r^3)/(4*b*q*r^3*(a-2)),-a*(-d+q*r)*n/(8*b*q*r*d^2),c*e*n/(8*b*q*r^3*(a-2)*d),0,a*(d^2+(a-2)*q*r^3)/(4*b*q*r^3*(a-2)),-a*(d+q*r)*n/(8*b*q*r*d^2),-c*e*n/(8*b*q*r^3*(a-2)*d),0;
a*d^2*(-d+q*r^3)/(b*e*n),-r^2*(-a^2+(a-2)*q*r)/(2*b*e),0,c*q*r^3*d/(b*n),-a*d^2*(d+q*r^3)/(b*e*n),r^2*(a^2+(a-2)*q*r)/(2*b*e),0,-c*q*r^3*d/(b*n);
-a*(-d+q*r^3)/(2*q*r*e),r*(-a^2+(a-2)*q*r)*n/(4*q*d^2*e),0,-c*r^2/(2*d),-a*(d+q*r^3)/(2*q*r*e),r*(a^2+(a-2)*q*r)*n/(4*q*d^2*e),0,-c*r^2/(2*d);
0,n/(2*q*r*d*e),-c*(-d+q*r^3)/(4*q*r^3),c*(-d^2+(a-2)*q*r^3)/(2*n),0,-n/(2*q*r*d*e),-c*(d+q*r^3)/(4*q*r^3),-c*(d^2+(a-2)*q*r^3)/(2*n);
-d/(a*(a-2)*e),0,c*(-a^2+(a-2)*q*r)/(4*a^2*(a-2)),-c*q*r^3*(-d+q*r)/(2*a*n),-d/(a*(a-2)*e),0,-c*(a^2+(a-2)*q*r)/(4*a^2*(a-2)),-c*q*r^3*(d+q*r)/(2*a*n);
-a*d/(q*r*(a-2)*e),0,c*(-a^2+(a-2)*q*r)/(4*q*r*(a-2)),-a*c*r^2*(-d+q*r)/(2*n),a*d/(q*r*(a-2)*e),0,c*(a^2+(a-2)*q*r)/(4*q*r*(a-2)),a*c*r^2*(d+q*r)/(2*n);
0,-r^2*n/(2*d^2*e),c*(-d+q*r^3)/(4*d),-c*q*r^3*(-d^2+(a-2)*q*r^3)/(2*d*n),0,-r^2*n/(2*d^2*e),-c*(d+q*r^3)/(4*d),-c*q*r^3*(d^2+(a-2)*q*r^3)/(2*d*n)]
end Brent.Paper2.Nonlinear.OriginalFrames
