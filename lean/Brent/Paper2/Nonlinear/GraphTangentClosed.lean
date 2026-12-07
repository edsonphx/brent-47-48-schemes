import Brent.Paper2.Nonlinear.DonorDivisionBoundary

/-! Closed graph tangent: Cayley--Hamilton removes the nested inverse
before the receiving coefficient certificates are formed. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphTangentClosed
open PhysicalSource GraphReflection DonorDivisionBoundary
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def den (h d z : K) := 4*d*(z+1)^2-h*h*z*(z+2)
def av (h d z : K) := -2*d*(z+1)*(z+2)/den h d z
def bv (h d z : K) := h*z*(z+2)/den h d z
def c0 (h d z : K) := -4*d*h*(z+1)*(z+2)/den h d z
def c1 (h d z : K) := (z+2)*(4*d*(z+1)^2-h*h*z*z)/den h d z

def fa (h d z : K) (a b : K) :=
  let e := a*a+h*a*b+d*b*b
  let ea := 2*a+h*b
  let ll := 1+2*a+h*b
  z*((1+ea)*ll+2*(a+e))+2*(ll+e)+2*a*(2+ea)

def fb (h d z : K) (a b : K) :=
  let e := a*a+h*a*b+d*b*b
  let eb := h*a+2*d*b
  let ll := 1+2*a+h*b
  z*(eb*ll+h*(a+e))+2*a*(h+eb)

theorem coefficient0 (h d z : K) (hd : den h d z ≠ 0) :
    (1+av h d z)*c0 h d z-d*bv h d z*c1 h d z =
      fb h d z (av h d z) (bv h d z) := by
  unfold av bv c0 c1 fb
  field_simp [hd] <;> unfold den <;> ring

theorem coefficient1 (h d z : K) (hd : den h d z ≠ 0) :
    (1+av h d z)*c1 h d z+bv h d z*c0 h d z+
      h*bv h d z*c1 h d z = -fa h d z (av h d z) (bv h d z) := by
  unfold av bv c0 c1 fa
  field_simp [hd] <;> unfold den <;> ring

theorem CH (B : M2 (K:=K)) : B*B=tr B • B-det B • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tr,det,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem tangent_product (B : M2 (K:=K)) (z : K)
    (hu : den (tr B) (det B) z≠0) :
    ((1+av (tr B) (det B) z) • (1 : M2)+bv (tr B) (det B) z • B)*
      (c0 (tr B) (det B) z • (1 : M2)+c1 (tr B) (det B) z • B)=
    fb (tr B) (det B) z (av (tr B) (det B) z) (bv (tr B) (det B) z) • (1 : M2)-
      fa (tr B) (det B) z (av (tr B) (det B) z) (bv (tr B) (det B) z) • B := by
  have h0 := coefficient0 (tr B) (det B) z hu
  have h1 := coefficient1 (tr B) (det B) z hu
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,CH B,smul_sub,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination ((1 : M2 (K:=K)) i j)*h0+B i j*h1

theorem tangent_closed (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).tg=Jinv b*(c0 (gauge b).h (gauge b).d b.z • (1 : M2)+
      c1 (gauge b).h (gauge b).d b.z • (gauge b).B) := by
  let g := gauge b
  have hd : den g.h g.d b.z≠0 := by
    unfold den
    exact (gauge_reflDen b u).symm ▸
      div_ne_zero u.refl (pow_ne_zero _ (denB_ne b.physical u.physical u.plus))
  have hv : g.V=(1+av g.h g.d b.z) • (1 : M2)+bv g.h g.d b.z • g.B := by
    rw [V_formula]
    rfl
  have ht := tangent_product g.B b.z hd
  change ((1+av g.h g.d b.z) • (1 : M2)+bv g.h g.d b.z • g.B)*_ = _ at ht
  have hp :
      (g.V*g.J)*(Jinv b*(c0 g.h g.d b.z • (1 : M2)+c1 g.h g.d b.z • g.B)) =
      fb g.h g.d b.z g.av g.bv • (1 : M2)-fa g.h g.d b.z g.av g.bv • g.B := by
    rw [mul_assoc g.V g.J,← mul_assoc g.J,J_right b u.physical.A,one_mul,hv]
    exact ht
  change cache (inv (g.V*g.J)*(fb g.h g.d b.z g.av g.bv • (1 : M2)-
    fa g.h g.d b.z g.av g.bv • g.B))=_
  rw [cache_eq,← hp,← mul_assoc,inv_left _ u.evenFrame,one_mul]

theorem tangent_closed_physical (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).tg=Jinv b*(
      c0 (hn b.physical/denB b.physical)
        (dn b.physical/(denB b.physical)^2) b.z • (1 : M2)+
      c1 (hn b.physical/denB b.physical)
        (dn b.physical/(denB b.physical)^2) b.z •
          ((denB b.physical)⁻¹ • BN b.physical)) := by
  rw [tangent_closed b u,gauge_h b u,gauge_d b u,gaugeB_binding b u]

end Brent.Paper2.Nonlinear.Receiving.GraphTangentClosed
