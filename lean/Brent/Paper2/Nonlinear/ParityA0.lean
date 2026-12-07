import Brent.Paper2.Nonlinear.OriginalFrames

/-! Exact factored parity coordinates from the original C151
bidirectional-data.json. Rows retain the original group order. -/
namespace Brent.Paper2.Nonlinear.OriginalFrames
variable {K : Type*} [Field K]
def parityA0 (v : Moduli K) : Matrix (Fin 8) (Fin 4) K :=
  let a := v.a; let b := v.b; let c := v.c; let r := v.r; let q := v.q
  let d := d v; let e := e v; let n := n v
  !![-n/(4*q*r^2*d),0,n/(4*q*r^2*d),0;
1/2,0,1/2,0;
0,n/(4*q*r^2*d),0,-n/(4*q*r^2*d);
0,1/2,0,1/2;
-a*(-d+q*r^2)/(4*d),(-a*d+(a-2)*q*r^2)/(4*d),a*(d+q*r^2)/(4*d),-(a*d+(a-2)*q*r^2)/(4*d);
-a*(-a*d+(a-2)*q*r^2)/(4*q*r^2),a*(a-2)*(-d+q*r^2)/(4*q*r^2),-a*(a*d+(a-2)*q*r^2)/(4*q*r^2),a*(a-2)*(d+q*r^2)/(4*q*r^2);
-(-a*d+(a-2)*q*r^2)/(4*d),(a-2)*(-d+q*r^2)/(4*d),(a*d+(a-2)*q*r^2)/(4*d),-(a-2)*(d+q*r^2)/(4*d);
a*(-d+q*r^2)/(4*q*r^2),-(-a*d+(a-2)*q*r^2)/(4*q*r^2),a*(d+q*r^2)/(4*q*r^2),-(a*d+(a-2)*q*r^2)/(4*q*r^2)]
end Brent.Paper2.Nonlinear.OriginalFrames
