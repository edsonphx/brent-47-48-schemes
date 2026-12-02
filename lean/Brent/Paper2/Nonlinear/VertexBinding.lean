import Brent.Paper2.Nonlinear.VertexData

/-! All eight identities of the nonlinear graph vertex relation.
The proof is a polynomial identity over an arbitrary commutative
ring: no specialization or modular zero inference. -/
namespace Brent.Paper2.Nonlinear.Vertex
open scoped BigOperators
open Base
variable {R : Type*} [CommRing R]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared_binding (b : Base R) :
    b.V*(b.M • b.E-b.Eprime)=(b.delta*b.M) • b.E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V,delta,d,h,X,det,E,Eprime,perm,w,M,q,k,f,D,B,W,F,G,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;> ring

def anchor : Base Rat := ⟨3,5,-6,-5/2⟩

theorem anchor_delta : anchor.delta= -1733004512722944 := by
  norm_num [anchor,delta,d,h,X,det,V,M,L0,L1,q,k,f,D,B,F,G,
    Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply]
theorem anchor_det : det anchor.V=95794486002955405599178752000 := by
  norm_num [anchor,delta,d,h,X,det,V,M,L0,L1,q,k,f,D,B,F,G,
    Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply]
theorem anchor_M : anchor.M= -10080 := by
  norm_num [anchor,delta,d,h,X,det,V,M,L0,L1,q,k,f,D,B,F,G,
    Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply]
theorem anchor_L0 : anchor.L0=349962240 := by
  norm_num [anchor,delta,d,h,X,det,V,M,L0,L1,q,k,f,D,B,F,G,
    Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply]
theorem anchor_L1 : anchor.L1=209664000 := by
  norm_num [anchor,delta,d,h,X,det,V,M,L0,L1,q,k,f,D,B,F,G,
    Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply]

end Brent.Paper2.Nonlinear.Vertex
