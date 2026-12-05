import Brent.Paper2.Nonlinear.PhysicalGraphGauge
import Brent.Paper2.Nonlinear.PhysicalGraphMatrices
import Brent.Paper2.Nonlinear.GraphReflectionPolynomials
import Brent.Paper2.Nonlinear.GraphMatrixIdentities

/-! Exact reflected graph binding. The two inverse graph matrices have
compact polynomial numerators in the physical coordinates. All sixteen
reflection entries are identities in A,T,z,w after denominator clearing,
not identities deduced from the marked point. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphReflection
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def Epair (p : Base K) (e : Fin 2) : Matrix (Fin 2) (Fin 4) K :=
  fun i j => E p (Fin.ofNat 4 (2*e.val+i.val)) j
def EprimePair (p : Base K) (e : Fin 2) : Matrix (Fin 2) (Fin 4) K :=
  fun i j => Eprime p (Fin.ofNat 4 (2*e.val+i.val)) j

/-! Factor the original four physical columns before applying the
reflection polynomial. The generic two-by-two identities below keep
the high-degree trace/determinant expressions opaque in the source
bindings. Every denominator is already included in UnitOpen. -/

private def evenFactor (p : Base K) : Matrix (Fin 2) (Fin 4) K :=
  !![-(p.A-p.T)/(8*p.T*G p),
      k p*p.A*(p.T+1)/(8*p.A*p.T*(p.A+1)*G p),
      -p.z/(8*p.T*(p.A+1)*p.w*(p.w+p.z)*(p.z+2)),0;
      -(p.T+1)/(8*p.T*G p),
      -k p*(p.A-p.T)/(8*p.A*p.T*(p.A+1)*G p),
      0,p.z/(8*p.A*p.w*k p*(p.w+p.z)*(p.z+2))]

private def oddFactor (p : Base K) : Matrix (Fin 2) (Fin 4) K :=
  !![-(p.A+p.T)/(8*p.T*(p.z+1)*G p),
      -k p*p.A*(p.T-1)/(8*p.A*p.T*(p.A+1)*(p.z+1)*G p),
      p.z/(8*p.T*(p.A+1)*p.w*(p.w+p.z)*(p.z+1)*(p.z+2)),0;
      (p.T-1)/(8*p.T*(p.z+1)*G p),
      -k p*(p.A+p.T)/(8*p.A*p.T*(p.A+1)*(p.z+1)*G p),
      0,p.z/(8*p.A*p.w*k p*(p.w+p.z)*(p.z+1)*(p.z+2))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_factor (p : Base K) (u : UnitOpen p) :
    Epair p 0=adj (BN p)*evenFactor p := by
  have hk : p.A + p.T ^ 2 ≠ 0 := u.k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Epair,E,Eraw,evenFactor,BN,adj,k,Matrix.mul_apply,
      Fin.sum_univ_two,Fin.ofNat] <;>
    field_simp [u.A,u.T,u.A1,hk,u.w,u.wz,u.z,u.z1,u.z2,u.G] <;>
    (try simp [PhysicalSource.L,G,G0,k,f,W]) <;> ring_nf <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_prime_factor (p : Base K) (u : UnitOpen p) :
    p.z • EprimePair p 0=(p.z+2) • (BN p*evenFactor p) := by
  have hk : p.A + p.T ^ 2 ≠ 0 := u.k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EprimePair,Eprime,Eraw,pair,reflectScale,evenFactor,BN,k,
      Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_two,smul_eq_mul,Fin.ofNat] <;>
    field_simp [u.A,u.T,u.A1,hk,u.w,u.wz,u.z,u.z1,u.z2,u.G] <;>
    (try simp [PhysicalSource.L,G,G0,k,f,W]) <;> ring_nf <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem odd_factor (p : Base K) (u : UnitOpen p) :
    Epair p 1=adj (ON p)*oddFactor p := by
  have hk : p.A + p.T ^ 2 ≠ 0 := u.k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Epair,E,Eraw,columnSign,oddFactor,ON,adj,k,Matrix.mul_apply,
      Fin.sum_univ_two,Fin.ofNat] <;>
    field_simp [u.A,u.T,u.A1,hk,u.w,u.wz,u.z,u.z1,u.z2,u.G] <;>
    (try simp [PhysicalSource.L,G,G0,k,f,W]) <;> ring_nf <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem odd_prime_factor (p : Base K) (u : UnitOpen p) :
    p.z • EprimePair p 1=(-(p.z+2)) • (ON p*oddFactor p) := by
  have hk : p.A + p.T ^ 2 ≠ 0 := u.k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EprimePair,Eprime,Eraw,pair,reflectScale,oddFactor,ON,k,
      Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_two,smul_eq_mul,Fin.ofNat] <;>
    field_simp [u.A,u.T,u.A1,hk,u.w,u.wz,u.z,u.z1,u.z2,u.G] <;>
    (try simp [PhysicalSource.L,G,G0,k,f,W]) <;> ring_nf <;> simp

private theorem even_adjugate_core (M : M2 (K:=K)) (z : K) :
    (((4*det M*(z+1)^2-tr M*tr M*z*(z+2)-
        2*det M*(z+1)*(z+2)) • (1 : M2 (K:=K)))+
      (tr M*z*(z+2)) • M)*
      (z • adj M-(z+2) • M)=
    (z*(4*det M*(z+1)^2-tr M*tr M*z*(z+2))) • adj M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,det,tr,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

private theorem odd_adjugate_core (M : M2 (K:=K)) (z : K) :
    adj (z • ((2*det M) • (1 : M2 (K:=K))-
      (tr M*(z+2)) • M))*
      (z • adj M+(z+2) • M)=
    (z*(-4*det M-tr M*tr M*z*(z+2))) • adj M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,det,tr,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

private theorem odd_trace (p : Base K) : tr (ON p)=hn p := by
  simp [tr,ON,hn,BN,PhysicalSource.L]
  ring

private theorem odd_det (p : Base K) :
    det (ON p)=(p.z+1)^2*dn p := by
  simp [det,ON,dn,BN,PhysicalSource.L]
  ring

private theorem odd_numerator (p : Base K) :
    NN p=p.z • ((2*det (ON p)) • (1 : M2 (K:=K))-
      (tr (ON p)*(p.z+2)) • ON p) := by
  rw [odd_trace,odd_det]
  ext i j
  simp only [NN,F,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem odd_scalar (p : Base K) :
    lvN p= -4*det (ON p)-tr (ON p)*tr (ON p)*p.z*(p.z+2) := by
  rw [odd_trace,odd_det]
  simp only [lvN,F]
  ring

private theorem even_physical_core (p : Base K) :
    VN p*(p.z • adj (BN p)-(p.z+2) • BN p)=
      (p.z*F p) • adj (BN p) := by
  simpa only [VN,F,hn,dn] using even_adjugate_core (BN p) p.z

private theorem odd_physical_core (p : Base K) :
    adj (NN p)*(p.z • adj (ON p)+(p.z+2) • ON p)=
      (p.z*lvN p) • adj (ON p) := by
  rw [odd_numerator,odd_scalar]
  exact odd_adjugate_core (ON p) p.z

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- All eight even reflection entries, cleared in the original
physical coordinate polynomials. -/
theorem even_reflection (p : Base K) (u : UnitOpen p) :
    VN p*(Epair p 0-EprimePair p 0)=F p • Epair p 0 := by
  have h : p.z • (VN p*(Epair p 0-EprimePair p 0))=
      p.z • (F p • Epair p 0) := by
    calc
      p.z • (VN p*(Epair p 0-EprimePair p 0))=
          VN p*(p.z • Epair p 0-p.z • EprimePair p 0) := by
        rw [← smul_sub,Matrix.mul_smul]
      _ = VN p*((p.z • adj (BN p)-(p.z+2) • BN p)*evenFactor p) := by
        rw [even_factor p u,even_prime_factor p u]
        simp only [Matrix.sub_mul,Matrix.smul_mul]
      _ = (p.z*F p) • (adj (BN p)*evenFactor p) := by
        rw [← Matrix.mul_assoc,even_physical_core,Matrix.smul_mul]
      _ = p.z • (F p • Epair p 0) := by
        rw [even_factor p u,smul_smul]
  ext i j
  apply mul_left_cancel₀ u.z
  simpa only [Matrix.smul_apply,smul_eq_mul] using
    congrArg (fun M : Matrix (Fin 2) (Fin 4) K => M i j) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- All eight odd reflection entries, including the corrected Eraw(3,3).
The integer coefficient identity does not invoke any modular rank. -/
theorem odd_reflection (p : Base K) (u : UnitOpen p) :
    adj (NN p)*(Epair p 1-EprimePair p 1)=lvN p • Epair p 1 := by
  have h : p.z • (adj (NN p)*(Epair p 1-EprimePair p 1))=
      p.z • (lvN p • Epair p 1) := by
    calc
      p.z • (adj (NN p)*(Epair p 1-EprimePair p 1))=
          adj (NN p)*(p.z • Epair p 1-p.z • EprimePair p 1) := by
        rw [← smul_sub,Matrix.mul_smul]
      _ = adj (NN p)*((p.z • adj (ON p)+(p.z+2) • ON p)*oddFactor p) := by
        rw [odd_factor p u,odd_prime_factor p u]
        simp only [Matrix.add_mul,Matrix.smul_mul,neg_smul,sub_neg_eq_add]
      _ = (p.z*lvN p) • (adj (ON p)*oddFactor p) := by
        rw [← Matrix.mul_assoc,odd_physical_core,Matrix.smul_mul]
      _ = p.z • (lvN p • Epair p 1) := by
        rw [odd_factor p u,smul_smul]
  ext i j
  apply mul_left_cancel₀ u.z
  simpa only [Matrix.smul_apply,smul_eq_mul] using
    congrArg (fun M : Matrix (Fin 2) (Fin 4) K => M i j) h

theorem actual_reflection (b : GraphBase K) (u : GraphOpen b) (e : Fin 2) :
    (if e=0 then (gauge b).V else (gauge b).Vo) *
      (Epair b.physical e-EprimePair b.physical e)=Epair b.physical e := by
  fin_cases e
  · change (gauge b).V * (Epair b.physical 0-EprimePair b.physical 0)=
      Epair b.physical 0
    rw [gaugeV_binding b u,Matrix.smul_mul,even_reflection _ u.physical,
      smul_smul,inv_mul_cancel₀ u.refl,one_smul]
  · change (gauge b).Vo * (Epair b.physical 1-EprimePair b.physical 1)=
      Epair b.physical 1
    rw [gaugeVo_binding b u,Matrix.smul_mul,odd_reflection _ u.physical,
      smul_smul,inv_mul_cancel₀ u.oddScalar,one_smul]

end Brent.Paper2.Nonlinear.Receiving.GraphReflection
