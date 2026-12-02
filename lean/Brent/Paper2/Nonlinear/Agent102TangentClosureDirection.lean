import Brent.Paper2.Nonlinear.Agent37CubicIdentityClosure
import Brent.Paper2.Nonlinear.ActualOddRulingDegree
import Brent.Paper2.Nonlinear.Agent68ScalarClosureTangent

/-! Agent 66: the physical cubic tangent direction in the ruling
coordinates, with both determinant slopes replaced by Pfaffians.
No modular zero test or quadratic ruling closure is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent102TangentClosure

open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualCubic ActualNumerators ActualCrossReduction
open ActualDonorCancellation ActualOddRulingDegree
open PhysicalReference (refA refB refS refR weightedZ rulingRatio)

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

theorem refB_pf (b : GraphBase F) (u : UnitOpen b.physical) (x : F)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hr : b.r ≠ 0) (hR : (refR b x).det ≠ 0)
    (hL : (Lfull b x).det ≠ 0) :
    refB b x = pf (block (weightedZ b) 0) / pg b x := by
  have hS := refS_pf_block b u x hd hc hr hR hL 0
  have h := congrArg (fun M : M4 (K:=F) => M 0 0)
    (actual_block b u x hd hc hr hR hL 0).1
  rw [← block_mul _ _ (A_even b u x hd hR hL) 0] at h
  unfold refB
  rw [hS]
  simp [pg,block,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at h ⊢
  linear_combination -h

theorem mixLeft_ruling (b : GraphBase F) (l m : F)
    (h : Ea b + rulingRatio b * Ec b = 0) :
    mixLeft (EtaArchive.actualSource b) l m 0 =
      -(Ec b * rulingD (rulingRatio b) m) / (m-l) := by
  rw [mixLeft_scalar]
  have he : Ea b = -(rulingRatio b * Ec b) := by linear_combination h
  rw [he]
  congr 1
  unfold rulingD
  ring

theorem mixRight_ruling (b : GraphBase F) (l m : F) (hne : l ≠ m)
    (h : Ea b + rulingRatio b * Ec b = 0) :
    mixRight (EtaArchive.actualSource b) l m 0 =
      Ec b * rulingD (rulingRatio b) l / (m-l) := by
  rw [← mix_swap (EtaArchive.actualSource b) l m hne, mixLeft_ruling b m l h]
  field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm] <;> ring

/-- The actual cubic has a tangent vector with no cubic-coefficient
    evaluations and no inverse-reference coefficients. -/
theorem physical_cubic_tangent {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hq : (chartCoeff b l m).ccd ≠ 0) :
    (chartCoeff b l m).c * (pg b l * rulingD (rulingRatio b) m) +
      (chartCoeff b l m).d * (pg b m * rulingD (rulingRatio b) l) = 0 := by
  have hratio := actual_boundary_ratio b o.graph o.donor o.ruling o.p0
  have h := (cubic_coeffs o).2.2
  dsimp only at h
  rw [mixLeft_ruling b l m hratio, mixRight_ruling b l m o.distinct hratio] at h
  have hb := Agent37CubicIdentity.actual_cubic_identity_both o hR hO
  rw [hb.1,hb.2] at h
  have hl := refB_pf b o.graph.physical l hd hc o.r o.refL o.gramL
  have hm := refB_pf b o.graph.physical m hd hc o.r o.refR o.gramR
  have hpl : pg b l ≠ 0 := pfG_ne b l o.refL o.gramL 0
  have hpm : pg b m ≠ 0 := pfG_ne b m o.refR o.gramR 0
  have hz : pf (block (weightedZ b) 0) ≠ 0 := by
    intro hz
    apply hq
    rw [hb.2,hl,hz,zero_div,zero_mul]
  rw [hl,hm] at h
  have hml : m-l ≠ 0 := sub_ne_zero.mpr o.distinct.symm
  have he : pf (block (weightedZ b) 0) * Ec b /
      (pg b l * pg b m * (m-l)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hz o.ec)
      (mul_ne_zero (mul_ne_zero hpl hpm) hml)
  have hprod : (pf (block (weightedZ b) 0) * Ec b /
      (pg b l * pg b m * (m-l))) *
      ((chartCoeff b l m).c * (pg b l * rulingD (rulingRatio b) m) +
       (chartCoeff b l m).d * (pg b m * rulingD (rulingRatio b) l)) = 0 := by
    field_simp [hpl,hpm,hml] at h ⊢
    linear_combination h
  exact (mul_eq_zero.mp hprod).resolve_left he

end Brent.Paper2.Nonlinear.Receiving.Agent102TangentClosure
