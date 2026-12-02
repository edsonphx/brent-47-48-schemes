import Brent.Paper2.Nonlinear.PhysicalGraphGauge
import Brent.Paper2.Nonlinear.PhysicalGraphMatrices
import Brent.Paper2.Nonlinear.GraphReflectionPolynomials
import Brent.Paper2.Nonlinear.GraphMatrixIdentities
import Brent.Paper2.Nonlinear.DonorAlgebra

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

/-- All eight even reflection entries, cleared in the original
physical coordinate polynomials. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem even_reflection (p : Base K) (u : UnitOpen p) :
    VN p*(Epair p 0-EprimePair p 0)=F p • Epair p 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [VN,F,hn,dn,BN,tr,det,Epair,EprimePair,E,Eprime,Eraw,pair,
      reflectScale,columnSign,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul,Fin.ofNat,
      PhysicalSource.L,G,G0,k,f,W] <;>
    field_simp [u.A,u.T,u.A1,u.k,u.w,u.wz,u.z,u.z1,u.z2,u.G] <;> ring

/-- All eight odd reflection entries, including the corrected Eraw(3,3).
The integer coefficient identity does not invoke any modular rank. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem odd_reflection (p : Base K) (u : UnitOpen p) :
    adj (NN p)*(Epair p 1-EprimePair p 1)=lvN p • Epair p 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [NN,lvN,F,hn,dn,BN,ON,tr,det,adj,Epair,EprimePair,E,Eprime,Eraw,pair,
      reflectScale,columnSign,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul,Fin.ofNat,PhysicalSource.L,G,G0,k,f,W] <;>
    field_simp [u.A,u.T,u.A1,u.k,u.w,u.wz,u.z,u.z1,u.z2,u.G] <;> ring

theorem actual_reflection (b : GraphBase K) (u : GraphOpen b) (e : Fin 2) :
    (if e=0 then (gauge b).V else (gauge b).Vo) *
      (Epair b.physical e-EprimePair b.physical e)=Epair b.physical e := by
  fin_cases e
  · simp only [Fin.isValue,if_pos rfl]
    rw [gaugeV_binding b u,Matrix.smul_mul,even_reflection _ u.physical,
      smul_smul,inv_mul_cancel₀ u.refl,one_smul]
  · simp only [show (1 : Fin 2)≠0 by decide,if_false]
    rw [gaugeVo_binding b u,Matrix.smul_mul,odd_reflection _ u.physical,
      smul_smul,inv_mul_cancel₀ u.oddScalar,one_smul]

end Brent.Paper2.Nonlinear.Receiving.GraphReflection
