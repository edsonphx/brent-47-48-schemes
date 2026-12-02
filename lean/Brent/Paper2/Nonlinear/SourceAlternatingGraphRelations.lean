import Brent.Paper2.Nonlinear.SourceAlternatingGraphData

namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem graph_f_W (b : Base K) :
    b.A*f b+W b=(b.A+1)*k b*b.z*(b.z+2) := by
  simp [f,W,k] <;> ring

theorem graph_G_W (b : Base K) :
    G b=W b+(b.A+1)*k b*b.w*(b.z+2) := by
  simp [G,G0,W] <;> ring

theorem graph_L_W (b : Base K) :
    L b=W b+(b.A-b.T)^2*b.w*(b.z+2) := by
  simp [L,W] <;> ring

theorem graph_k (b : Base K) :
    (b.A+1)*k b=(b.A-b.T)^2+b.A*(b.T+1)^2 := by
  simp [k] <;> ring

theorem graph_G_L (b : Base K) :
    G b=L b+b.A*(b.T+1)^2*b.w*(b.z+2) := by
  rw [graph_G_W,graph_L_W,graph_k]
  ring

theorem graph_cg_W (b : Base K) :
    cgNum b=b.z*W b+
      (2*(b.A-b.T)^2*b.z*b.w+
        ((b.A-b.T)^2-b.A*(b.T+1)^2)*b.w^2)*(b.z+2) := by
  simp [cgNum,W] <;> ring

theorem graph_cg_L (b : Base K) :
    cgNum b=(b.w+b.z)*L b-
      b.A*b.w*((b.T+1)^2*b.w*(b.z+2)-4*b.T) := by
  simp [cgNum,L] <;> ring

theorem graph_trace (b : Base K) :
    b.A*b.w*(b.z+2)*f b-b.z*(b.w+b.z)*W b=
      b.z*(b.z+2)*G b-2*(b.w+b.z)*(b.z+1)*W b := by
  linear_combination b.w*(b.z+2)*(graph_f_W b)-b.z*(b.z+2)*(graph_G_W b)

theorem graph_product (b : Base K) :
    b.A*b.w*(b.z+2)*
        (b.w*(b.A-b.T)^2*f b+(b.w+b.z)*(b.T+1)^2*W b)+
      cgNum b*W b=b.z*G b*L b := by
  rw [graph_cg_W,graph_G_W,graph_L_W]
  linear_combination
    b.w^2*(b.z+2)*(b.A-b.T)^2*(graph_f_W b)-
      b.z*b.w*(b.z+2)*W b*(graph_k b)

end Brent.Paper2.Nonlinear.SourceAlternating
