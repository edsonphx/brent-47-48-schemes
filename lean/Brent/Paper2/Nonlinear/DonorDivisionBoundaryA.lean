import Brent.Paper2.Nonlinear.BoundaryCorrectionPolynomials
import Brent.Paper2.Nonlinear.DonorDivisionBoundary

/-! Exact four-variable reduction of the a-boundary row used in
the original C195 donor division. No inverse of the odd frame is
expanded. The four polynomial frame equations are independent
coefficient checks; the denominator is an explicit source unit. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
open PhysicalSource GraphReflection
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Independently checked exact determinant factors. -/
theorem even_frame_factor (p : Base K) :
    det (VN p)=frameFactor p*F p := by
  have hdet (a b : K) (M : M2 (K:=K)) :
      det (a • (1 : M2)+b • M)=a^2+a*b*tr M+b^2*det M := by
    simp [det,tr,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    ring
  have hdn : dn p= -4*p.A*p.T*p.w*(p.w+p.z)*G p := by
    simp [dn,det,BN,PhysicalSource.L,G,G0,k]
    ring
  have hf : frameFactor p=dn p*p.z^2 := by
    rw [hdn]
    unfold frameFactor
    ring
  rw [VN,hdet,hf]
  change (F p-2*dn p*(p.z+1)*(p.z+2))^2+
    (F p-2*dn p*(p.z+1)*(p.z+2))*(hn p*p.z*(p.z+2))*hn p+
    (hn p*p.z*(p.z+2))^2*dn p=dn p*p.z^2*F p
  unfold F
  ring


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd_frame_factor (p : Base K) :
    det (NN p)= -frameFactor p*lvN p*(p.z+1)^2 := by
  have hdet (a b : K) (M : M2 (K:=K)) :
      det (a • (1 : M2)-b • M)=a^2-a*b*tr M+b^2*det M := by
    simp [det,tr,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    ring
  have ht : tr (ON p)=hn p := by
    simp [hn,tr,BN,ON]
    ring
  have hd : det (ON p)=dn p*(p.z+1)^2 := by
    simp [dn,det,BN,ON,PhysicalSource.L]
    ring
  have hdn : dn p= -4*p.A*p.T*p.w*(p.w+p.z)*G p := by
    simp [dn,det,BN,PhysicalSource.L,G,G0,k]
    ring
  have hf : frameFactor p=dn p*p.z^2 := by
    rw [hdn]
    unfold frameFactor
    ring
  rw [NN,hdet,ht,hd,hf]
  unfold lvN F
  ring

theorem xN_ne (b : GraphBase K) (u : GraphOpen b) :
    xN b.physical≠0 := by
  change -(b.A-b.T)*(b.T+1)*(b.z+2)*b.physical.w*(b.physical.w+b.z)≠0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr u.minus) u.Tp) u.physical.z2) u.physical.w) u.physical.wz

theorem BN01_relation (p : Base K) : BN p 0 1=p.A*xN p := by
  simp [BN,xN] <;> ring

theorem J_boundary_a (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).J*boundaryVector b 0=
      (xN b.physical)⁻¹ • (BN b.physical-BN b.physical 0 0 • (1 : M2)) := by
  have hx := xN_ne b u
  have hc (p : Base K) : cg p=(BN p 0 0-BN p 1 1)/xN p := by
    have hn : (p.A-p.T)^2*(p.w+p.z)^2*(p.z+2)-
        p.A*(p.T+1)^2*p.w^2*(p.z+2)-4*p.A*p.T*p.z=
          -(BN p 0 0-BN p 1 1) := by
      simp [BN,PhysicalSource.L]
      ring
    have hd : p.w*(p.A-p.T)*(p.T+1)*(p.w+p.z)*(p.z+2)= -xN p := by
      simp [xN,BN]
      ring
    rw [cg,hn,hd]
    exact neg_div_neg_eq _ _
  have hJ : (gauge b).J=(!![0,-b.A;1,0] : M2 (K:=K)) := rfl
  have h10 : BN b.physical 1 0=xN b.physical := rfl
  rw [hJ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryVector,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul,BN01_relation,h10,hc] <;>
    field_simp [hx] <;> ring

/-- Cayley--Hamilton at size two, before any physical expansion. -/
theorem VN_boundary_product (p : Base K) :
    VN p*(BN p-BN p 0 0 • (1 : M2))=
      alphaN p • (1 : M2)+betaN p • BN p := by
  have hv : VN p=aN p • (1 : M2)+bN p • BN p := rfl
  rw [hv]
  unfold alphaN betaN dn
  -- Keep the four entries of BN and the two scalar weights opaque.
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [det,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

def boundaryAY (b : GraphBase K) : M2 (K:=K) :=
  cache ((gauge b).V*(gauge b).J*boundaryVector b 0)

theorem boundaryAY_clear (b : GraphBase K) (u : GraphOpen b) :
    boundaryAY b=(F b.physical*xN b.physical)⁻¹ •
      (alphaN b.physical • (1 : M2)+betaN b.physical • BN b.physical) := by
  rw [boundaryAY,cache_eq,mul_assoc,J_boundary_a b u,gaugeV_binding b u,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,VN_boundary_product]
  congr 1
  ring

def boundaryABeta (b : GraphBase K) : K := boundaryAY b 0 1/(gauge b).B 0 1
def boundaryAAlpha (b : GraphBase K) : K :=
  boundaryAY b 0 0-boundaryABeta b*(gauge b).B 0 0

theorem beta_clear (b : GraphBase K) (u : GraphOpen b) :
    boundaryABeta b=denB b.physical*betaN b.physical/
      (F b.physical*xN b.physical) := by
  unfold boundaryABeta
  rw [boundaryAY_clear b u,gaugeB_binding b u]
  have h01 : BN b.physical 0 1≠0 :=
    by rw [BN01_relation]; exact mul_ne_zero u.physical.A (xN_ne b u)
  simp [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  field_simp [h01,denB_ne _ u.physical u.plus,u.refl,xN_ne b u] <;> ring

theorem alpha_clear (b : GraphBase K) (u : GraphOpen b) :
    boundaryAAlpha b=alphaN b.physical/(F b.physical*xN b.physical) := by
  unfold boundaryAAlpha
  rw [beta_clear b u,boundaryAY_clear b u,gaugeB_binding b u]
  simp [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  field_simp [denB_ne _ u.physical u.plus,u.refl,xN_ne b u] <;> ring

def boundaryAEll (b : GraphBase K) : K :=
  (2*boundaryAAlpha b+b.z*(gauge b).h*boundaryABeta b/(b.z+1))/(gauge b).lv

theorem ell_clear (b : GraphBase K) (u : GraphOpen b) :
    boundaryAEll b=ellN b.physical/(xN b.physical*lvN b.physical) := by
  have hz : b.z+1≠0 := u.physical.z1
  unfold boundaryAEll
  rw [alpha_clear b u,beta_clear b u,gauge_h b u,gauge_lv b u]
  unfold ellN
  simp only [physical_z]
  field_simp [denB_ne _ u.physical u.plus,u.refl,xN_ne b u,u.oddScalar,hz] <;> ring

def boundaryAOddN (b : GraphBase K) : M2 (K:=K) :=
  (boundaryAAlpha b+(gauge b).h*boundaryABeta b) • (1 : M2)-
    ((b.z+1)*boundaryABeta b) • (gauge b).Bo

theorem oddN_clear (b : GraphBase K) (u : GraphOpen b) :
    boundaryAOddN b=(F b.physical*xN b.physical*(b.z+1))⁻¹ •
      oddN b.physical := by
  have hz : b.z+1≠0 := u.physical.z1
  unfold boundaryAOddN
  rw [alpha_clear b u,beta_clear b u,gauge_h b u,gaugeBo_binding b u]
  ext i j
  simp [oddN,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [denB_ne _ u.physical u.plus,u.refl,xN_ne b u,hz] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Compact cleared frame equation, verified in four independent
entries over the characteristic-zero polynomial ring. -/
theorem odd_a_frame_entry (p : Base K) (i j : Fin 2) :
    F p*(adj (NN p)* (!![0,-p.A;1,0] : M2)*oddAN p) i j=
      p.A*(p.z+1)*(lvN p*adj (oddN p) i j-ellN p*adj (NN p) i j) := by
  have hp0 : pN0 p=BN p 0 0*(p.z+1)^2-ON p 0 0 := by
    simp [pN0,BN,ON,PhysicalSource.L,W]
    ring
  have hp1 : pN1 p=BN p 0 0*(p.z+1)^2-ON p 1 1 := by
    rw [pN1,hp0]
    ring
  have hb : BN p 1 1=hn p-BN p 0 0 := by
    simp only [hn,tr]
    ring
  have ho : ON p 1 1=hn p-ON p 0 0 := by
    simp [hn,tr,BN,ON]
    ring
  have h01 : ON p 0 1=p.A*ON p 1 0 := by
    simp [ON]
    ring
  have hd0 : det (ON p)=dn p*(p.z+1)^2 := by
    simp [dn,det,BN,ON,PhysicalSource.L]
    ring
  have hd : ON p 0 0*(hn p-ON p 0 0)-p.A*(ON p 1 0)^2=dn p*(p.z+1)^2 := by
    simp only [det,ho,h01] at hd0
    linear_combination hd0
  fin_cases i <;> fin_cases j <;>
    simp [oddAN,hp0,hp1,oddN,ellN,alphaN,betaN,aN,bN,NN,lvN,F,
      hb,ho,h01,adj,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul]
  · linear_combination (p.A*hn p*p.z*(p.z+2)*
      (4*dn p*(p.z+1)^2-hn p*hn p*p.z*(p.z+2)))*hd
  · ring
  · ring
  · linear_combination (p.A*hn p*p.z*(p.z+2)*
      (4*dn p*(p.z+1)^2-hn p*hn p*p.z*(p.z+2)))*hd


theorem boundaryA_frame (b : GraphBase K) (u : GraphOpen b) :
    ((gauge b).Vo*(gauge b).J)*boundaryAValue b.physical=
      (gauge b).lv⁻¹ • adj (boundaryAOddN b)-boundaryAEll b • (gauge b).Vo := by
  have ha : b.A≠0 := u.physical.A
  have hz : b.z+1≠0 := u.physical.z1
  rw [gaugeVo_binding b u,gauge_lv b u,oddN_clear b u,ell_clear b u,
    adj_smul]
  unfold boundaryAValue
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  ext i j
  have h := odd_a_frame_entry b.physical i j
  change F b.physical*(adj (NN b.physical)*(gauge b).J*oddAN b.physical) i j=
    b.A*(b.z+1)*(lvN b.physical*adj (oddN b.physical) i j-
      ellN b.physical*adj (NN b.physical) i j) at h
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,physical_A,physical_z]
  field_simp [ha,hz,u.refl,u.oddScalar,xN_ne b u] <;>
    linear_combination h

theorem boundary_a (b : GraphBase K) (u : GraphOpen b) :
    boundaryRow b (gauge b) 0=
      ![ellN b.physical/(xN b.physical*lvN b.physical),
        boundaryAValue b.physical 0 0,boundaryAValue b.physical 0 1,
        boundaryAValue b.physical 1 0] := by
  let VJ := (gauge b).Vo*(gauge b).J
  have h := boundaryA_frame b u
  have ha : cache (inv VJ*((gauge b).lv⁻¹ • adj (boundaryAOddN b)-
      boundaryAEll b • (gauge b).Vo))=boundaryAValue b.physical := by
    rw [cache_eq,← h,← mul_assoc,inv_left _ u.oddFrame,one_mul]
  change (![boundaryAEll b,
    (cache (inv VJ*((gauge b).lv⁻¹ • adj (boundaryAOddN b)-
      boundaryAEll b • (gauge b).Vo))) 0 0,
    (cache (inv VJ*((gauge b).lv⁻¹ • adj (boundaryAOddN b)-
      boundaryAEll b • (gauge b).Vo))) 0 1,
    (cache (inv VJ*((gauge b).lv⁻¹ • adj (boundaryAOddN b)-
      boundaryAEll b • (gauge b).Vo))) 1 0] : Fin 4 → K)=_
  rw [ha,ell_clear b u]

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
