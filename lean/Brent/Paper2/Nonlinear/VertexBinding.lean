import Brent.Paper2.Nonlinear.VertexFactorization

/-! All eight identities of the nonlinear graph vertex relation.
The proof is a polynomial identity over an arbitrary commutative
ring: no specialization or modular zero inference. -/
namespace Brent.Paper2.Nonlinear.Vertex
open scoped BigOperators
open Base
variable {R : Type*} [CommRing R]

private def primitive (a c e : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a,c;c,e]

private def frame (A T z k : R) : Matrix (Fin 2) (Fin 4) R :=
  !![(A+1)*(A-T),-k*(T+1),-z*k,0;
     A*(A+1)*(T+1),k*(A-T),0,z*T*(A+1)]

private theorem E_factor (b : Base R) :
    b.E=primitive (-b.B*b.F)
      (4*b.T*b.y*(b.A-b.T)*(b.T+1)*(b.z+2)*b.B)
      (-16*b.T^2*b.y*b.G) * frame b.A b.T b.z b.k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E,primitive,frame,Matrix.mul_apply,Fin.sum_univ_two,
      F_factor,D_factor,W_factor,f_factor,B,G] <;> ring

private theorem X_factor (b : Base R) :
    b.X=!![-b.B*b.F,
      b.A*(4*b.T*b.y*(b.A-b.T)*(b.T+1)*(b.z+2)*b.B);
      4*b.T*b.y*(b.A-b.T)*(b.T+1)*(b.z+2)*b.B,
      b.A*(-16*b.T^2*b.y*b.G)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X] <;> ring

-- The vertex identity is small when the three entries of the symmetric
-- primitive matrix remain parameters. The original polynomial data is
-- substituted only after this generic ring identity has been certified.
private theorem factored_binding (A T z k a c e : R) :
    let X : Matrix (Fin 2) (Fin 2) R := !![a,A*c;c,A*e]
    let E := primitive a c e * frame A T z k
    let M := z*A*T*(A+1)*k
    let w : Fin 4 → R :=
      ![A*T*(A+1)^2*(z+2),-T*k^2*(z+2),
        -A*k^2*(z+2),T^2*(A+1)^2*(z+2)]
    let Eprime : Matrix (Fin 2) (Fin 4) R :=
      fun i j => if i=0 then A*w j*E 1 (perm j)
        else -w j*E 0 (perm j)
    let h := a+A*e
    let d := det X
    let delta := 4*d*(z+1)^2-h^2*z*(z+2)
    let V := z • ((2*d*(z+1)) • (1 : Matrix (Fin 2) (Fin 2) R)-
      (h*(z+2)) • X)
    V*(M • E-Eprime)=(delta*M) • E := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primitive,frame,det,perm,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.one_apply] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared_binding (b : Base R) :
    b.V*(b.M • b.E-b.Eprime)=(b.delta*b.M) • b.E := by
  unfold Eprime
  simpa only [V,delta,d,h,X_factor,E_factor,M,w,det,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Matrix.of_apply] using
    factored_binding b.A b.T b.z b.k (-b.B*b.F)
      (4*b.T*b.y*(b.A-b.T)*(b.T+1)*(b.z+2)*b.B)
      (-16*b.T^2*b.y*b.G)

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
