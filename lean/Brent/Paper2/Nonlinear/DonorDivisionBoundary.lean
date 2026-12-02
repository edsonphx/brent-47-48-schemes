import Brent.Paper2.Nonlinear.PhysicalGraphGauge
import Brent.Paper2.Nonlinear.RulingParameters

/-! Simplification of the actual b-direction of the boundary correction.
This removes the nested two-by-two inverse from one of the two terms
of the donor-division identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
open PhysicalSource GraphReflection
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem B01_ne (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).B 0 1≠0 := by
  have ha : b.A≠0 := u.physical.A
  have hz2 : b.z+2≠0 := u.physical.z2
  have hwz : b.physical.w+b.z≠0 := u.physical.wz
  rw [gaugeB_binding b u]
  simp [BN,Matrix.smul_apply,smul_eq_mul,denB_ne _ u.physical u.plus,
    ha,u.minus,u.Tp,hz2,u.physical.w,hwz]

theorem lv_ne (b : GraphBase K) (u : GraphOpen b) : (gauge b).lv≠0 := by
  rw [gauge_lv b u]
  exact div_ne_zero u.oddScalar (mul_ne_zero u.refl u.physical.z1)

theorem J_square (b : GraphBase K) :
    (gauge b).J*(gauge b).J=(-b.A) • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gauge,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,
      Fin.sum_univ_two,smul_eq_mul]

def Jinv (b : GraphBase K) : M2 (K:=K) := !![0,1;-b.A⁻¹,0]

theorem J_right (b : GraphBase K) (ha : b.A≠0) :
    (gauge b).J*Jinv b=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jinv,gauge,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,ha]

theorem frame_cancel (b : GraphBase K) (u : GraphOpen b) :
    inv ((gauge b).Vo*(gauge b).J)*(gauge b).Vo=Jinv b := by
  calc
    _ = inv ((gauge b).Vo*(gauge b).J)*((gauge b).Vo*((gauge b).J*Jinv b)) := by
      rw [J_right b u.physical.A,mul_one]
    _ = inv ((gauge b).Vo*(gauge b).J)*(((gauge b).Vo*(gauge b).J)*Jinv b) := by
      rw [mul_assoc ((gauge b).Vo) ((gauge b).J) (Jinv b)]
    _ = _ := by
      rw [← mul_assoc (inv ((gauge b).Vo*(gauge b).J))
        ((gauge b).Vo*(gauge b).J) (Jinv b),
        inv_left _ u.oddFrame,one_mul]

def rawN (g : Gauge K) (z : K) : M2 (K:=K) :=
  (1+g.av+g.h*g.bv) • (1 : M2)-((z+1)*g.bv) • g.Bo

theorem Vo_formula (b : GraphBase K) :
    (gauge b).Vo=(gauge b).lv⁻¹ • adj (rawN (gauge b) b.z) := by
  change cache (_ • adj (cache _))=_
  rw [cache_eq,cache_eq]
  rfl

theorem V_formula (b : GraphBase K) :
    (gauge b).V=(1+(gauge b).av) • (1 : M2)+(gauge b).bv • (gauge b).B := by
  change cache _=_
  rw [cache_eq]
  rfl

theorem lv_formula (b : GraphBase K) :
    (gauge b).lv=1+2*(gauge b).av+b.z*(gauge b).h*(gauge b).bv/(b.z+1) := rfl

theorem adj_smul (a : K) (M : M2 (K:=K)) :
    adj (a • M)=a • adj M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj,Matrix.smul_apply,smul_eq_mul]

/-- The source b-row has only two nonzero odd mixing entries.
In particular no expanded rational matrix inverse is needed. -/
theorem boundary_b (b : GraphBase K) (u : GraphOpen b) :
    boundaryRow b (gauge b) 2=
      ![-b.A*(1+(gauge b).lv)/(gauge b).lv,0,
        b.A/(gauge b).lv,-1/(gauge b).lv] := by
  let g := gauge b
  change boundaryRow b g 2= ![-b.A*(1+g.lv)/g.lv,0,b.A/g.lv,-1/g.lv]
  have hb : g.B 0 1≠0 := B01_ne b u
  have hl : g.lv≠0 := lv_ne b u
  have ha : b.A≠0 := u.physical.A
  have hV : g.V=(1+g.av) • (1 : M2)+g.bv • g.B := V_formula b
  have hVo : g.Vo=g.lv⁻¹ • adj (rawN g b.z) := Vo_formula b
  have hFrame : inv (g.Vo*g.J)*g.Vo=Jinv b := frame_cancel b u
  have hY : cache (g.V*g.J*boundaryVector b 2)=(-b.A) • g.V := by
    rw [cache_eq]
    change g.V*g.J*g.J=_
    rw [mul_assoc,J_square b,Matrix.mul_smul,mul_one]
  let Y := cache (g.V*g.J*boundaryVector b 2)
  let beta := Y 0 1/g.B 0 1
  let alpha := Y 0 0-beta*g.B 0 0
  let ell := (2*alpha+b.z*g.h*beta/(b.z+1))/g.lv
  have hbeta : beta= -b.A*g.bv := by
    dsimp only [beta,Y]
    rw [hY,hV]
    simp [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    field_simp [hb] <;> ring
  have halpha : alpha= -b.A*(1+g.av) := by
    dsimp only [alpha]
    rw [hbeta]
    dsimp only [Y]
    rw [hY,hV]
    simp [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    ring
  have hell : ell= -b.A*(1+g.lv)/g.lv := by
    dsimp only [ell]
    apply congrArg (fun x : K => x/g.lv)
    rw [halpha,hbeta]
    have h := lv_formula b
    change g.lv=1+2*g.av+b.z*g.h*g.bv/(b.z+1) at h
    rw [h]
    ring
  let N := (alpha+g.h*beta) • (1 : M2)-((b.z+1)*beta) • g.Bo
  have hN : N=(-b.A) • rawN g b.z := by
    dsimp only [N,rawN]
    rw [halpha,hbeta]
    simp only [smul_sub,smul_smul]
    module
  let Ao := cache (inv (g.Vo*g.J)*(g.lv⁻¹ • adj N-ell • g.Vo))
  have hAo : Ao=(b.A/g.lv) • Jinv b := by
    dsimp only [Ao]
    rw [cache_eq,hN,adj_smul,smul_smul]
    have he : (g.lv⁻¹*(-b.A)) • adj (rawN g b.z)=(-b.A) • g.Vo := by
      rw [hVo,smul_smul]
      congr 1
      ring
    rw [he,← sub_smul,Matrix.mul_smul,hFrame,hell]
    congr 1
    field_simp [hl] <;> ring
  have hbrow : boundaryRow b g 2= ![ell,Ao 0 0,Ao 0 1,Ao 1 0] := by
    rfl
  rw [hbrow,hell,hAo]
  ext j
  fin_cases j <;> simp [Jinv,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [ha,hl] <;> ring

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionBoundary
