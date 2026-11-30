import Brent.Paper2.Archive.Ambient.Polynomial

/-! Exact common-denominator numerator of the original mode-2 embedding. -/
namespace Brent.Paper2.Archive.AmbientChart
open scoped AmbientChart

def embedding2 : Fin 16 → Fin 8 → S :=
  let a := t 0; let b := t 1; let f := t 4; let g := t 5
  let B := a*b*f
  ![![0,g*(a-b),0,-b*g*(a-b)*(f-g-1),0,-b*g^2*(a-b),b*f*g*(a-b),b*g*(a-b)],
    ![a^2*f,2*a*f,a*f*(a*f-a*g-a+b*f-b*g-b+g+1),a*f*(g+1),a*f,-a*f*g*(a+b),a*f*(2*a*f-a*g-2*a+2*b*f-b*g+g+1),0],
    ![0,0,0,0,0,0,0,B],
    ![0,-a*f,-B*f,-B*(g+1),-B,B*g,-2*B*f,-B],
    ![0,-b*g,0,b^2*g*(f-g-1),0,b^2*g^2,-(b^2)*f*g,-(b^2)*g],
    ![0,0,0,0,0,0,B,0],
    ![0,0,0,0,0,0,0,0],
    ![0,B,0,0,0,0,0,0],
    ![0,b*g,B*g,b*g*(a*f-b*f+b*g+b),0,-(b^2)*g^2,b*f*g*(a+b),b^2*g],
    ![0,0,B,0,0,0,0,0],
    ![0,0,0,B,0,0,0,0],
    ![0,0,0,0,B,0,0,0],
    ![B,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,B,0,0],
    ![0,2*B,B*f,B*(g+1),B,-B*(g+1),2*B*f,0]]

end Brent.Paper2.Archive.AmbientChart
