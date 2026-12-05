import Brent.Paper2.Nonlinear.BoundaryScalarNorm
import Brent.Paper2.Nonlinear.ActualDonorCancellation

/-! The physical mixing factors have a common graph-only obstruction.
The moving-root parameter does not introduce additional zeros on the
nondegenerate Mobius chart. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphMixingObstruction
open PhysicalSource ActualDonorCancellation ActualNumerators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem mix_left_factor (b : GraphBase K) (p l m : K)
    (hp : Ea b+p*Ec b=0) :
    mixLeft (EtaArchive.actualSource b) l m 0=
      -(rulingD p m*Ec b)/(m-l) := by
  rw [mixLeft_scalar,show Ea b= -p*Ec b by linear_combination hp]
  congr 1
  unfold rulingD
  ring

theorem mix_right_factor (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hp : Ea b+p*Ec b=0) :
    mixRight (EtaArchive.actualSource b) l m 0=
      -(rulingD p l*Ec b)/(l-m) := by
  rw [← mix_swap _ l m hne,mix_left_factor b p m l hp]

theorem actual_mix_units_iff (b : GraphBase K) (v : Input K) (l m : K)
    (u : GraphReflection.GraphOpen b)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hM : (ActualRulingRatio.rulingMatrix b).det≠0)
    (h0 : ruling b (gauge b) 0≠0)
    (hs : l+m= -cg b.physical-v.u*ruling b (gauge b) 1)
    (ht : l*m=v.u*ruling b (gauge b) 0-b.A)
    (hne : l≠m)
    (hn : let p := PhysicalReference.rulingRatio b
          p*cg b.physical+b.A*p^2-1≠0) :
    (mixLeft (EtaArchive.actualSource b) l m 0≠0 ↔ Ec b≠0) ∧
    (mixRight (EtaArchive.actualSource b) l m 0≠0 ↔ Ec b≠0) := by
  let p := PhysicalReference.rulingRatio b
  have hp := actual_boundary_ratio b u hδ hM h0
  obtain ⟨hl,hm,_,_⟩ := actual_ruling_roots b v l m h0 hs ht
  have hDl := rulingD_ne b p l m hl hn
  have hDm := rulingD_ne b p m l hm hn
  rw [mix_left_factor b p l m hp,mix_right_factor b p l m hne hp]
  simp [div_ne_zero_iff,hDl,hDm,sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm]

theorem ec_factor (b : GraphBase K) (u : GraphReflection.GraphOpen b) :
    Ec b= -b.A*(1+(gauge b).lv)/(gauge b).lv := by
  unfold Ec
  rw [DonorDivisionBoundary.boundary_b b u]
  rfl

theorem ec_unit_iff (b : GraphBase K) (u : GraphReflection.GraphOpen b) :
    Ec b≠0 ↔ 1+(gauge b).lv≠0 := by
  rw [ec_factor b u]
  simp [div_ne_zero_iff,DonorDivisionBoundary.lv_ne b u,u.physical.A]

/-- The original scalar boundary relation already supplies both
nonzero factors used by the physical Mobius chart. -/
theorem actual_scalar_units (b : GraphBase K)
    (u : GraphReflection.GraphOpen b)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hM : (ActualRulingRatio.rulingMatrix b).det≠0)
    (h0 : ruling b (gauge b) 0≠0) :
    Ec b≠0 ∧
      PhysicalReference.rulingRatio b*cg b.physical+
        b.A*(PhysicalReference.rulingRatio b)^2-1≠0 :=
  DonorDivisionBoundary.boundary_scalar_units b u
    (PhysicalReference.rulingRatio b) (actual_boundary_ratio b u hδ hM h0)

end Brent.Paper2.Nonlinear.Receiving.GraphMixingObstruction
