import Brent.Paper2.Archive.Ambient.Polynomial

/-! Exact common-denominator numerator of the original mode-1 embedding. -/
namespace Brent.Paper2.Archive.AmbientChart
open scoped AmbientChart

def embedding1 : Fin 16 → Fin 8 → S :=
  let d := t 2; let e := t 3; let f := t 4; let g := t 5
  let B := e^2*f*g
  ![![0,B,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,B],
    ![-(e^2)*f*g^2,-e*f*g^2*(d-e),e*f*g*(d-1),-e*f*g*(d+e-1),f*g*(d*e*f-d*f+e^2*g+e^2),f*g*(d^2*f-d*e*f-d*f+e^2*g+e^2),f*g*(d^2*f-d*f+e^2*g+e^2),e*f*g*(e-1)],
    ![0,0,0,0,B,0,0,0],
    ![B,0,-(e^2)*f,e^2*f,-e*f^2*(e-1),-e*f^2*(d-e-1),-e*f^2*(d-1),0],
    ![0,0,B,0,0,0,0,0],
    ![0,-(e^2)*g^2,e^2*g*(g+1),-(e^2)*g*(g+1),e*f*g*(e-1),e*f*g*(d-1),e*f*g*(d-1),e^2*g^2],
    ![0,0,0,0,0,B,0,0],
    ![0,e*f*g*(d-2*e),-e*f*(d-e),e*f*(d-e),-(f^2)*(d-e)*(e-1),-(f^2)*(d-e)*(d-e-1),-(f^2)*(d-1)*(d-e),0],
    ![0,0,-e*f*g*(e-1),e*f*g*(e-1),0,0,0,-e*f*g*(e-1)],
    ![0,e^2*g^2,-e*g*(e*g+e-f),e*g*(e*f+e*g+e-f),-e*f*g*(e-1),-e*f*g*(d-1),-e*f*g*(d-1),-e*g*(e*f+e*g-f)],
    ![0,0,0,0,0,0,B,0],
    ![B,0,0,0,0,0,0,0],
    ![0,0,0,B,0,0,0,0],
    ![-(e^2)*f*g^2,-e*f*g^2*(d-e),e*f*g*(d-1),-e*f*g*(d+e-1),f*g*(d*e*f-d*f+e^2*g+e^2-e),f*g*(d^2*f-d*e*f+d*e-d*f+e^2*g+e^2-e),f*g*(d^2*f+d*e-d*f+e^2*g+e^2-e),e*f*g*(e-1)],
    ![0,0,0,0,e*f*g*(e-1),e*f*g*(d-1),e*f*g*(d-1),0]]

end Brent.Paper2.Archive.AmbientChart
