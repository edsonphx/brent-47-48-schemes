import Brent.Paper2.Nonlinear.RulingGraphNumerator
import Brent.Paper2.Nonlinear.RulingMatrixData

/-! The original ruling matrix is a unit on the physical graph open.
Its determinant follows from the shape of the physical graph numerator
and a quadratic norm identity; no determinant premise is added. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingMatrixUnits
open PhysicalSource GraphReflection RulingGraphNumerator ActualRulingRatio
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 0

private theorem numerator_cross (p : Base K) :
    BN p 0 1=p.A*BN p 1 0 := by
  simp [BN] <;> ring

private theorem numerator_diagonal (p : Base K) (u : UnitOpen p)
    (hm : p.A-p.T≠0) (ht : p.T+1≠0) :
    BN p 0 0-BN p 1 1=cg p*BN p 1 0 := by
  simp [BN,cg,PhysicalSource.L]
  field_simp [u.w,u.wz,u.z2,hm,ht] <;> ring

private theorem coefficient_norm (A c a b : K) (B : M2 (K:=K))
    (hc : B 0 1=A*B 1 0)
    (hd : B 0 0-B 1 1=c*B 1 0) :
    (-b*B 0 1)*((-b*B 0 1)-c*(a+b*B 0 0))-
      A*(a+b*B 0 0)*(a+b*B 0 0)=
      -A*(a^2+tr B*a*b+det B*b^2) := by
  have he : B 0 0=c*B 1 0+B 1 1 := sub_eq_iff_eq_add.mp hd
  simp only [tr,det]
  rw [hc,he]
  ring

private theorem numerator_norm (p : Base K) :
    aNumer p^2+hn p*aNumer p*bNumer p+dn p*bNumer p^2=
      dn p*(F p)^2 := by
  unfold aNumer bNumer F
  ring

private theorem numerator_determinant (p : Base K) (u : UnitOpen p)
    (hm : p.A-p.T≠0) (ht : p.T+1≠0) :
    tgNumer p 1 1*(tgNumer p 1 1-cg p*(-tgNumer p 1 0))-
      p.A*(-tgNumer p 1 0)*(-tgNumer p 1 0)=
      -p.A*dn p*(F p)^2 := by
  have h0 : tgNumer p 1 1= -bNumer p*BN p 0 1 := by
    simp [tgNumer,jNumer,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;> ring
  have h1 : -tgNumer p 1 0=aNumer p+bNumer p*BN p 0 0 := by
    simp [tgNumer,jNumer,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;> ring
  rw [h0,h1,coefficient_norm p.A (cg p) (aNumer p) (bNumer p) (BN p)
    (numerator_cross p) (numerator_diagonal p u hm ht)]
  change -p.A*(aNumer p^2+hn p*aNumer p*bNumer p+dn p*bNumer p^2)=_
  rw [numerator_norm]
  ring

/-- Exact determinant of the matrix used by the original ruling definition. -/
theorem determinant_formula (b : GraphBase K) (u : GraphOpen b) :
    (rulingMatrix b).det= -(gauge b).d*(b.z+2)^2/b.A := by
  let p := b.physical
  let k := (b.z+2)/tgDen p
  let t := tgNumer p 1 1
  let e := -tgNumer p 1 0
  have ht : (gauge b).tg 1 1=k*t := by
    simpa only [Matrix.smul_apply,smul_eq_mul] using
      congrArg (fun M : M2 (K:=K) => M 1 1) (tg_formula b u)
  have he : -(gauge b).tg 1 0=k*e := by
    rw [tg_formula b u]
    change -(k*tgNumer p 1 0)=k*(-tgNumer p 1 0)
    ring
  have hm : (rulingMatrix b).det=
      k^2*(t*(t-cg p*e)-b.A*e*e) := by
    simp only [rulingMatrix,Matrix.det_fin_two,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const,ht,he]
    ring
  rw [hm]
  change k^2*(tgNumer p 1 1*(tgNumer p 1 1-cg p*(-tgNumer p 1 0))-
    p.A*(-tgNumer p 1 0)*(-tgNumer p 1 0))=_
  rw [numerator_determinant p u.physical u.minus u.Tp,gauge_d b u]
  have ha : b.A≠0 := u.physical.A
  have hden := denB_ne b.physical u.physical u.plus
  dsimp only [k,p,tgDen]
  simp only [physical_A]
  field_simp [ha,hden,u.refl] <;> ring

/-- The original ruling determinant is already nonzero on the physical
graph open, so it need not be an independent chart hypothesis. -/
theorem determinant_nonzero (b : GraphBase K) (u : GraphOpen b) :
    (rulingMatrix b).det≠0 := by
  have hd : (gauge b).d≠0 := by
    rw [gauge_d b u]
    exact div_ne_zero (dn_nonzero b.physical u.physical)
      (pow_ne_zero 2 (denB_ne b.physical u.physical u.plus))
  rw [determinant_formula b u]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd)
    (pow_ne_zero 2 u.physical.z2)) u.physical.A

end Brent.Paper2.Nonlinear.Receiving.RulingMatrixUnits
