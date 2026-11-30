import Brent.Paper2.Nonlinear.OriginalFrames

/-! Exact factored parity coordinates from the original C151
bidirectional-data.json. Rows retain the original group order. -/
namespace Brent.Paper2.Nonlinear.OriginalFrames
variable {K : Type*} [Field K]
def parityC1 (v : Moduli K) : Matrix (Fin 8) (Fin 8) K :=
  let a := v.a; let b := v.b; let c := v.c; let r := v.r; let q := v.q
  let d := d v; let e := e v; let n := n v
  !![1/2,0,0,0,1/2,0,0,0;
0,1/2,0,0,0,1/2,0,0;
0,-a*n/(4*q*r*d^2),0,0,0,a*n/(4*q*r*d^2),0,0;
q*r*d/n,0,0,0,-q*r*d/n,0,0,0;
0,0,1/2,0,0,0,1/2,0;
0,0,0,1/2,0,0,0,1/2;
0,0,0,-b*q*r^3/n,0,0,0,b*q*r^3/n;
0,0,-b*n/(4*q*r*d^2),0,0,0,b*n/(4*q*r*d^2),0]
end Brent.Paper2.Nonlinear.OriginalFrames
