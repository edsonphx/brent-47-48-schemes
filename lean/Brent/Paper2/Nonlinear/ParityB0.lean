import Brent.Paper2.Nonlinear.OriginalFrames

/-! Exact factored parity coordinates from the original C151
bidirectional-data.json. Rows retain the original group order. -/
namespace Brent.Paper2.Nonlinear.OriginalFrames
variable {K : Type*} [Field K]
def parityB0 (v : Moduli K) : Matrix (Fin 8) (Fin 8) K :=
  let a := v.a; let b := v.b; let c := v.c; let r := v.r; let q := v.q
  let d := d v; let e := e v; let n := n v
  !![(a*r+d)/(4*b),-d*(r+1)/(4*b*r),0,0,-(a*r-d)/(4*b),-d*(r-1)/(4*b*r),0,0;
-r*(a*r+d)/(2*e),d*(r+1)/(2*e),0,0,-r*(a*r-d)/(2*e),-d*(r-1)/(2*e),0,0;
(r+1)/4,-(a*r+d)/(4*a*r),0,0,-(r-1)/4,-(a*r-d)/(4*a*r),0,0;
-d*(r+1)/(4*b*r),d*(a*r+d)/(4*a*b*r^2),0,0,-d*(r-1)/(4*b*r),-d*(a*r-d)/(4*a*b*r^2),0,0;
0,0,-a*r*d*(r+1)/(2*b*e),-d*(a*r+d)/(2*b*e),0,0,-a*r*d*(r-1)/(2*b*e),d*(a*r-d)/(2*b*e);
0,0,-a*r*(a*r+d)/(2*b*e),-a*d*(r+1)/(2*b*e),0,0,-a*r*(a*r-d)/(2*b*e),a*d*(r-1)/(2*b*e);
0,0,-d*(a*r+d)/(2*b*e),-d^2*(r+1)/(2*b*r*e),0,0,d*(a*r-d)/(2*b*e),-d^2*(r-1)/(2*b*r*e);
0,0,-a*d*(r+1)/(2*b*e),-d*(a*r+d)/(2*b*r*e),0,0,a*d*(r-1)/(2*b*e),-d*(a*r-d)/(2*b*r*e)]
end Brent.Paper2.Nonlinear.OriginalFrames
