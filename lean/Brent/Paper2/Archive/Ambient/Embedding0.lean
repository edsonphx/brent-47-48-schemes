import Brent.Paper2.Archive.Ambient.Polynomial

/-! Exact common-denominator numerator of the original mode-0 embedding. -/
namespace Brent.Paper2.Archive.AmbientChart
open scoped AmbientChart

def embedding0 : Fin 16 → Fin 8 → S :=
  let a := t 0; let b := t 1; let d := t 2; let e := t 3
  let B := b^2*e
  ![![0,b^2*(d-e),0,0,0,-(b^2)*(d-2*e),b^2*(d-e),0],
    ![0,0,0,0,0,0,B,0],
    ![0,0,0,0,0,B,0,0],
    ![0,B,0,0,0,0,0,0],
    ![-b*e*(a+b-1),b*(a*d-a*e+a-b*d-b*e+b+e-1),-b*e*(a-b),0,-b*(a-2*b*e+b+e-1),a^2*e-(a^2)-a*b*d+3*a*b*e-a*b-a*e+a+b^2*d-2*b^2*e,-(a^2)*e+a^2+a*b*d-2*a*b*e+a*b+a*e-a-(b^2)*d+b^2*e,-b*(a*e-a+2*b*e-b-e+1)],
    ![-b*e*(a+b-1),b*(a+b-1)*(d-e+1),-b*(a*e+b*d+b*e-b),b^2*(2*e-1),-b*(a+b*d+e-1),(a+b-1)*(a*e-a-b*d+b*e),-(a^2)*e+a^2+a*b*d-a*b*e+a*b+a*e-a+b^2*d-2*b^2*e-b*d+b*e,-b*(e-1)*(a+b-1)],
    ![-b*e*(a+b-1),b*(a+b-1)*(d-e+1),-b*e*(a+b),2*B,-b*(a+b+e-1),a^2*e-(a^2)-a*b*d+3*a*b*e-a*b-a*e+a-(b^2)*d+b*d-b*e,-(a+b-1)*(a*e-a-b*d+b*e),-b*(e-1)*(a+b-1)],
    ![0,0,0,0,0,0,0,B],
    ![0,0,B,0,0,0,0,0],
    ![0,0,-(b^2)*(d-1),b^2*(e-1),-(b^2)*(d-1),0,0,0],
    ![0,0,0,B,0,0,0,0],
    ![0,0,0,0,B,0,0,0],
    ![0,b^2*(e-1),0,0,-(b^2)*(e-1),-a*b*(e-1),a*b*(e-1),b^2*(e-1)],
    ![-B,B,b^2*(d-1),-(b^2)*(e-1),b^2*(d-e-1),0,B,0],
    ![0,2*B,b^2*(d-1),-(b^2)*(e-1),b^2*(d-2*e-1),-a*b*e,b*e*(a+b),B],
    ![B,0,0,0,0,0,0,0]]

end Brent.Paper2.Archive.AmbientChart
