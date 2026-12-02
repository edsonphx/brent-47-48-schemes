import Brent.Paper2.Nonlinear.VertexData

/-! Factored polynomial identities for the exact graph vertex data.
These hold over every commutative ring. Keeping the source discriminant
and trace factored avoids expanding thousands of scalar monomials when
checking the final vertex relation. -/
namespace Brent.Paper2.Nonlinear.Vertex
open Base
variable {R : Type*} [CommRing R]

theorem q_factor (b : Base R) :
    b.q = (b.A-b.T)^2+4*b.A*b.T := by
  unfold q
  ring

theorem f_factor (b : Base R) :
    b.f = (b.T+1)^2*b.z*(b.z+2)+4*b.T := by
  unfold f
  ring

theorem W_factor (b : Base R) :
    b.W = (b.A-b.T)^2*b.z*(b.z+2)-4*b.A*b.T := by
  unfold W
  ring

theorem F_factor (b : Base R) :
    b.F = (b.T+1)^2*(b.z+2)*b.B-4*b.T*b.q := by
  unfold F B
  rw [f_factor]
  ring

theorem D_factor (b : Base R) :
    b.D = -(b.T+1)^2*(b.z+2)*b.B-4*b.T*b.G := by
  unfold D B G k q
  rw [f_factor]
  ring

theorem determinant_relation (b : Base R) :
    b.F*b.G-b.y*(b.A-b.T)^2*(b.T+1)^2*(b.z+2)^2*b.B = b.q*b.D := by
  rw [F_factor, D_factor]
  unfold G
  ring

theorem det_factor (b : Base R) :
    b.d = 16*b.A*b.T^2*b.y*b.B*b.q*b.D := by
  simp only [d, det, X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  calc
    _ = (16*b.A*b.T^2*b.y*b.B)*
        (b.F*b.G-b.y*(b.A-b.T)^2*(b.T+1)^2*(b.z+2)^2*b.B) := by ring
    _ = _ := by rw [determinant_relation]; ring

theorem mixed_relation (b : Base R) : b.B-b.z*b.G = -b.y*b.W := by
  rw [W_factor]
  unfold B G
  ring

theorem trace_factor (b : Base R) :
    b.h = b.B*b.D-4*b.T*b.q*b.y*b.W := by
  simp only [h, X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  calc
    _ = b.B*b.D+4*b.T*b.q*(b.B-b.z*b.G) := by
      rw [F_factor, D_factor]
      unfold B
      ring
    _ = _ := by rw [mixed_relation]; ring

end Brent.Paper2.Nonlinear.Vertex
