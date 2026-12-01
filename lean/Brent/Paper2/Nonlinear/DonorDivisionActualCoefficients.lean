import Brent.Paper2.Nonlinear.DonorDivisionPolynomial

/-! Bind the reduced polynomials to the actual archived correction
and to the two boundary rows of the receiving graph. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionActualCoefficients
open PhysicalSource SourceAlternating DonorDivisionWords DonorDivisionPolynomial
open DonorDivisionBoundary GraphReflection EtaDivisionData
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def etaMatrix (b : GraphBase K) : M2 :=
  !![EtaArchive.correction b 0,EtaArchive.correction b 1;
    EtaArchive.correction b 2,-EtaArchive.correction b 0]

def boundaryMatrix (b : GraphBase K) (i : Fin 3) : M2 :=
  let v:=boundaryRow b (gauge b) i
  !![v 1,v 2;v 3,-v 1]

def aScale (p : Base K) : K :=
  GraphReflection.F p/(p.A*xN p*lvN p*(p.z+1))

def eScale (p : Base K) : K :=
  GraphReflection.F p/(p.A*(p.z+1)*lvN p*etaDen p)

theorem boundaryA_binding (b : GraphBase K) (u : GraphOpen b) :
    boundaryMatrix b 0=aScale b.physical • oddAN b.physical := by
  unfold boundaryMatrix
  rw [boundary_a b u]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryAValue,aScale,oddAN,Matrix.smul_apply,smul_eq_mul]

theorem boundaryC_binding (b : GraphBase K) (u : GraphOpen b) :
    boundaryMatrix b 2=aScale b.physical • cNumer b.physical := by
  unfold boundaryMatrix
  rw [boundary_b b u,gauge_lv b u]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aScale,cNumer,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [u.physical.A,u.physical.z1,u.refl,u.oddScalar,xN_ne b u] <;> ring

theorem eta_binding (b : GraphBase K) (u : GraphOpen b)
    (he : etaDen b.physical≠0) :
    etaMatrix b=eScale b.physical • etaNumer b.physical := by
  have h7 := f7_binding b.physical
  have h9 := f9_binding b.physical
  rw [f7_factor] at h7
  rw [f9_factor] at h9
  have h10 := f10_binding b.physical
  have h16 := f16_binding b.physical
  have h17 := f17_binding b.physical
  have h18 := f18_binding b.physical
  have hd := etaDen_binding b.physical
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [etaMatrix,EtaArchive.correction,EtaArchive.slot,EtaArchive.factors,
      h7,h9,h10,h16,h17,h18,hd,eScale,etaNumer,Fin.sum_univ_succ,
      Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [u.physical.A,u.physical.z1,u.oddScalar,he] <;> ring

theorem xN_cgDen (p : Base K) : xN p= -cgDen p := by
  simp [xN,BN,cgDen]
  ring

theorem zScale_binding (p : Base K) (hr : p.r≠0) :
    zScale p=zUnit p*etaDen p := by
  unfold zScale
  rw [z_unit_factor]
  field_simp [hr]

theorem etaNumer_flip (p : Base K) : etaNumer (flip p)= -etaNumer p := by
  have h10 : f10P (flip p)=f10P p := rfl
  have h16 : f16P (flip p)=f16P p := rfl
  have h17 : f17P (flip p)=f17P p := rfl
  have h18 : f18P (flip p)=f18P p := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [etaNumer,h10,h16,h17,h18,flip,Matrix.neg_apply] <;> ring

theorem etaDen_flip (p : Base K) : etaDen (flip p)= -etaDen p := by
  simp [etaDen,denomDataP,denomDataTerms,value,flip,Fin.prod_univ_succ] <;> ring

theorem eScale_flip (p : Base K) : eScale (flip p)= -eScale p := by
  unfold eScale
  rw [etaDen_flip]
  change GraphReflection.F p/(p.A*(p.z+1)*lvN p*(-etaDen p))=_
  simp

theorem mix_smul (p : Base K) (c : K) (M : M2) (h : Fin 2) :
    mix p (c • M) h=c • mix p M h := by
  simp [mix,Matrix.smul_apply,smul_eq_mul,smul_add,smul_smul]

theorem weighted_scaled (p : Base K) (hr : p.r≠0)
    (hx : xN p≠0) (he : etaDen p≠0) (h : Fin 2) :
    cgDen p • ((DonorPolynomial.P p 1*tinyAdj p)*
      (((p0 p).transpose*rd p)*mix p (aScale p • oddAN p) h+
       ((p1 p).transpose*rd p)*mix p (aScale p • cNumer p) h))=
      (zScale p*pf (tiny p)) • mix p (eScale p • etaNumer p) h := by
  simp only [mix_smul,Matrix.mul_smul,← smul_add,smul_smul]
  rw [cleared_weighted,zScale_binding p hr]
  congr 1
  have hc : cgDen p= -xN p := by rw [xN_cgDen,neg_neg]
  unfold aScale eScale
  rw [hc]
  field_simp [hx,he]
  ring

theorem weighted_actual (b : GraphBase K) (u : GraphOpen b)
    (hr : b.physical.r≠0) (he : etaDen b.physical≠0) (h : Fin 2) :
    cgDen b.physical • ((DonorPolynomial.P b.physical 1*tinyAdj b.physical)*
      (((p0 b.physical).transpose*rd b.physical)*mix b.physical (boundaryMatrix b 0) h+
       ((p1 b.physical).transpose*rd b.physical)*mix b.physical (boundaryMatrix b 2) h))=
      (zScale b.physical*pf (tiny b.physical)) • mix b.physical (etaMatrix b) h := by
  rw [boundaryA_binding b u,boundaryC_binding b u,eta_binding b u he]
  exact weighted_scaled b.physical hr (xN_ne b u) he h

theorem weighted_actual_flip (b : GraphBase K) (u : GraphOpen b)
    (hr : b.physical.r≠0) (he : etaDen b.physical≠0) (h : Fin 2) :
    let p:=flip b.physical
    cgDen p • ((DonorPolynomial.P p 1*tinyAdj p)*
      (((p0 p).transpose*rd p)*mix p (boundaryMatrix b 0) h+
       ((p1 p).transpose*rd p)*mix p (boundaryMatrix b 2) h))=
      (zScale p*pf (tiny p)) • mix p (etaMatrix b) h := by
  dsimp only
  rw [boundaryA_binding b u,boundaryC_binding b u,eta_binding b u he]
  have ha : aScale (flip b.physical)=aScale b.physical := rfl
  have hb : oddAN (flip b.physical)=oddAN b.physical := rfl
  have hc : cNumer (flip b.physical)=cNumer b.physical := rfl
  have hd : xN (flip b.physical)=xN b.physical := rfl
  have hm : eScale (flip b.physical) • etaNumer (flip b.physical)=
      eScale b.physical • etaNumer b.physical := by
    rw [eScale_flip,etaNumer_flip]
    simp
  rw [← ha,← hb,← hc,← hm]
  apply weighted_scaled
  · simpa [flip] using hr
  · rw [hd]
    exact xN_ne b u
  · simpa [etaDen_flip] using he

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionActualCoefficients
