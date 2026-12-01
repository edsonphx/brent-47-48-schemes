import Brent.Paper2.Nonlinear.DonorDivisionBoundary

/-! Exact four-variable reduction of the a-boundary row used in
the original C195 donor division. No inverse of the odd frame is
expanded. The four polynomial frame equations are independent
coefficient checks; the denominator is an explicit source unit. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
open PhysicalSource GraphReflection
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def aN (p : Base K) : K := F p-2*dn p*(p.z+1)*(p.z+2)
def bN (p : Base K) : K := hn p*p.z*(p.z+2)
def xN (p : Base K) : K := BN p 1 0
def alphaN (p : Base K) : K := -(aN p*BN p 0 0+bN p*dn p)
def betaN (p : Base K) : K := aN p+bN p*BN p 1 1
def ellN (p : Base K) : K := 2*alphaN p*(p.z+1)+p.z*hn p*betaN p
def oddN (p : Base K) : M2 :=
  ((alphaN p+hn p*betaN p)*(p.z+1)) • (1 : M2)-betaN p • ON p

def pN0 (p : Base K) : K :=
  -(p.z+2)*(p.w+p.z)^2*W p
def pN1 (p : Base K) : K := pN0 p+ON p 0 0-ON p 1 1
def oddAN (p : Base K) : M2 :=
  !![-p.A*ON p 1 0,p.A*pN1 p;-pN0 p,p.A*ON p 1 0]

def frameFactor (p : Base K) : K :=
  -4*p.A*p.T*p.w*(p.w+p.z)*p.z^2*G p

/-- Independently checked exact determinant factors. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem even_frame_factor (p : Base K) :
    det (VN p)=frameFactor p*F p := by
  simp [VN,F,hn,dn,BN,det,tr,frameFactor,PhysicalSource.L,G,G0,k,
    Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd_frame_factor (p : Base K) :
    det (NN p)= -frameFactor p*lvN p*(p.z+1)^2 := by
  simp [NN,lvN,F,hn,dn,BN,ON,det,tr,frameFactor,PhysicalSource.L,G,G0,k,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;> ring

theorem xN_ne (b : GraphBase K) (u : GraphOpen b) :
    xN b.physical≠0 := by
  simp [xN,BN,u.minus,u.Tp,u.physical.z2,u.physical.w,u.physical.wz]

theorem BN01_relation (p : Base K) : BN p 0 1=p.A*xN p := by
  simp [BN,xN] <;> ring

theorem J_boundary_a (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).J*boundaryVector b 0=
      (xN b.physical)⁻¹ • (BN b.physical-BN b.physical 0 0 • (1 : M2)) := by
  have hx := xN_ne b u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryVector,gauge,BN,xN,PhysicalSource.L,cg,
      Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
      Fin.sum_univ_two,smul_eq_mul] <;>
    field_simp [u.minus,u.Tp,u.physical.z2,u.physical.w,u.physical.wz] <;> ring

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

def boundaryAY (b : GraphBase K) : M2 :=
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
  unfold boundaryAEll
  rw [alpha_clear b u,beta_clear b u,gauge_h b u,gauge_lv b u]
  unfold ellN
  field_simp [denB_ne _ u.physical u.plus,u.refl,xN_ne b u,u.oddScalar,
    u.physical.z1] <;> ring

def boundaryAOddN (b : GraphBase K) : M2 :=
  (boundaryAAlpha b+(gauge b).h*boundaryABeta b) • (1 : M2)-
    ((b.z+1)*boundaryABeta b) • (gauge b).Bo

theorem oddN_clear (b : GraphBase K) (u : GraphOpen b) :
    boundaryAOddN b=(F b.physical*xN b.physical*(b.z+1))⁻¹ •
      oddN b.physical := by
  unfold boundaryAOddN
  rw [alpha_clear b u,beta_clear b u,gauge_h b u,gaugeBo_binding b u]
  ext i j
  simp [oddN,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [denB_ne _ u.physical u.plus,u.refl,xN_ne b u,u.physical.z1] <;> ring

/-- Compact cleared frame equation, verified in four independent
entries over the characteristic-zero polynomial ring. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd_a_frame_entry (p : Base K) (i j : Fin 2) :
    F p*(adj (NN p)* (!![0,-p.A;1,0] : M2)*oddAN p) i j=
      p.A*(p.z+1)*(lvN p*adj (oddN p) i j-ellN p*adj (NN p) i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [oddAN,pN0,pN1,oddN,ellN,alphaN,betaN,aN,bN,xN,NN,lvN,F,hn,dn,
      BN,ON,adj,det,tr,PhysicalSource.L,W,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

def boundaryAValue (p : Base K) : M2 :=
  (F p/(p.A*xN p*lvN p*(p.z+1))) • oddAN p

theorem boundaryA_frame (b : GraphBase K) (u : GraphOpen b) :
    ((gauge b).Vo*(gauge b).J)*boundaryAValue b.physical=
      (gauge b).lv⁻¹ • adj (boundaryAOddN b)-boundaryAEll b • (gauge b).Vo := by
  rw [gaugeVo_binding b u,gauge_lv b u,oddN_clear b u,ell_clear b u,
    adj_smul]
  unfold boundaryAValue
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  ext i j
  have h := odd_a_frame_entry b.physical i j
  change F b.physical*(adj (NN b.physical)*(gauge b).J*oddAN b.physical) i j=
    b.A*(b.z+1)*(lvN b.physical*adj (oddN b.physical) i j-
      ellN b.physical*adj (NN b.physical) i j) at h
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [u.physical.A,u.physical.z1,u.refl,u.oddScalar,xN_ne b u] <;>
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
