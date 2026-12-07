import Brent.Paper2.Nonlinear.OriginalFrames

/-! Exact factored parity coordinates from the original C151
bidirectional-data.json. Rows retain the original group order. -/
namespace Brent.Paper2.Nonlinear.OriginalFrames
variable {K : Type*} [Field K]
def parityB1 (v : Moduli K) : Matrix (Fin 8) (Fin 8) K :=
  let a := v.a; let b := v.b; let c := v.c; let r := v.r; let q := v.q
  let d := d v; let e := e v; let n := n v
  !![1/2,0,0,0,1/2,0,0,0;
0,1/2,0,0,0,1/2,0,0;
0,-d/(2*a*r),0,0,0,d/(2*a*r),0,0;
r/2,0,0,0,-r/2,0,0,0;
0,0,1/2,0,0,0,1/2,0;
0,0,0,1/2,0,0,0,1/2;
0,0,0,-d/(2*b*r),0,0,0,d/(2*b*r);
0,0,-d/(2*b*r),0,0,0,d/(2*b*r),0]
end Brent.Paper2.Nonlinear.OriginalFrames
