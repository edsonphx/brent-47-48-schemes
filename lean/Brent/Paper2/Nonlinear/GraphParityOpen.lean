import Brent.Paper2.Nonlinear.PhysicalGraphGauge
import Brent.Paper2.Nonlinear.GraphParityPhysicalMatrices
import Brent.Paper2.Nonlinear.ParityGraphFrames

/-! The exact physical parity map preserves the complete graph open.
The two graph matrices and the two vertex frames are exchanged.
Every transformed denominator is proved nonzero before constructing
the transformed open, so no transformed-open premise is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphParityOpen
open PhysicalSource GraphReflection GraphParityMatrices
open GraphParityPhysicalMatrices ParityBoundaryCoefficients ParityGraphFrames
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The frame formulas need the two already identified graph
coefficients and scalar units, independently of the frame units. -/
private theorem gauge_frames_of_coefficients (b : GraphBase K)
    (u : UnitOpen b.physical) (hp : b.A+b.T≠0)
    (hF : F b.physical≠0) (hl : lvN b.physical≠0)
    (hB : (gauge b).B=(denB b.physical)⁻¹ • BN b.physical)
    (hBo : (gauge b).Bo=(denB b.physical*(b.z+1)^2)⁻¹ • ON b.physical) :
    (gauge b).V=evenValue b.physical ∧ (gauge b).Vo=oddValue b.physical := by
  have hdB := denB_ne b.physical u hp
  have hz : b.z+1≠0 := u.z1
  have hh : (gauge b).h=hn b.physical/denB b.physical := by
    change tr (gauge b).B=_
    rw [hB]
    simp [tr, hn, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hd : (gauge b).d=dn b.physical/(denB b.physical)^2 := by
    change det (gauge b).B=_
    rw [hB]
    simp [det, dn, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_pow]
    ring
  have hden : 4*(gauge b).d*(b.z+1)^2-
      (gauge b).h*(gauge b).h*b.z*(b.z+2)=F b.physical/(denB b.physical)^2 := by
    rw [hh, hd]
    unfold F
    simp only [physical_z]
    field_simp [hdB] <;> ring
  have hav : (gauge b).av= -2*dn b.physical*(b.z+1)*(b.z+2)/F b.physical := by
    change -2*(gauge b).d*(b.z+1)*(b.z+2)/
      (4*(gauge b).d*(b.z+1)^2-(gauge b).h*(gauge b).h*b.z*(b.z+2))=_
    rw [hden, hd]
    field_simp [hdB, hF] <;> ring
  have hbv : (gauge b).bv=hn b.physical*b.z*(b.z+2)*denB b.physical/F b.physical := by
    change (gauge b).h*b.z*(b.z+2)/
      (4*(gauge b).d*(b.z+1)^2-(gauge b).h*(gauge b).h*b.z*(b.z+2))=_
    rw [hden, hh]
    field_simp [hdB, hF] <;> ring
  have hlv : (gauge b).lv=lvN b.physical/(F b.physical*(b.z+1)) := by
    change 1+2*(gauge b).av+b.z*(gauge b).h*(gauge b).bv/(b.z+1)=_
    rw [hav, hh, hbv]
    unfold lvN
    simp only [physical_z]
    field_simp [hdB, hF, hz] <;> ring
  constructor
  · change cache ((1+(gauge b).av) • (1 : M2 (K:=K))+
        (gauge b).bv • (gauge b).B)=_
    rw [cache_eq, hav, hbv, hB]
    ext i j
    simp [evenValue, VN, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hdB, hF] <;> ring
  · change cache ((gauge b).lv⁻¹ • adj (cache ((1+(gauge b).av+
        (gauge b).h*(gauge b).bv) • (1 : M2 (K:=K))-
        ((b.z+1)*(gauge b).bv) • (gauge b).Bo)))=_
    rw [cache_eq, cache_eq, hlv, hav, hh, hbv, hBo]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [oddValue, NN, adj, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] <;>
      field_simp [hdB, hF, hl, hz] <;> ring

/-- The complete transformed graph open follows from the original
one and the visible odd diagonal factor `T-1`. -/
theorem graph_open (b : GraphBase K) (o : GraphOpen b) (htm : b.T-1≠0) :
    GraphOpen (graphParityInvolution b) := by
  let c := graphParityInvolution b
  have hphys : c.physical=parityInvolution b.physical :=
    graphParityInvolution_physical b o.plus o.minus o.physical.z1
  have u : UnitOpen c.physical :=
    graphParityInvolution_physical_open b o.physical o.plus o.minus
  have hp : c.A+c.T≠0 := by
    simpa [c, graphParityInvolution, sub_eq_add_neg] using o.minus
  have hm : c.A-c.T≠0 := by
    simpa [c, graphParityInvolution] using o.plus
  have ht : c.T+1≠0 := by
    simpa [c, graphParityInvolution, neg_sub, sub_eq_add_neg, add_comm]
      using neg_ne_zero.mpr htm
  have hg : ActualGraph.g1 c.A c.T c.z c.y≠0 :=
    graphParity_g1_nonzero b o.plus o.minus o.physical.z1 o.g1
  have hy : (graphY c.A c.T c.z c.y c.c).det≠0 :=
    (evenCoordinates_det_ne b o.physical.T o.physical.A1 o.minus o.plus
      o.Tp o.physical.z1).2 o.oddGraph
  have hyo : (had c.physical (graphY c.A c.T c.z c.y c.c)).det≠0 :=
    (oddCoordinates_det_ne b o.physical.T o.physical.A1 o.minus o.plus
      o.Tp htm o.physical.z1).2 o.evenGraph
  have hY : graphY c.A c.T c.z c.y c.c=physicalY c.physical := by
    change evenCoordinates (graphParityInvolution b)=physicalY c.physical
    rw [hphys]
    calc
      _ = (b.z+1)⁻¹ • oddCoordinates b :=
        evenCoordinates_transform b o.physical.T o.physical.A1 o.minus o.plus
          o.Tp o.physical.z1
      _ = (b.z+1)⁻¹ • had b.physical (physicalY b.physical) := by
        rw [← physicalY_binding b o]
        rfl
      _ = physicalY (parityInvolution b.physical) :=
        (physicalY_transform b.physical o.physical o.minus o.Tp).symm
  have hF : F c.physical≠0 := by
    rw [hphys, F_transform b.physical o.physical.z1]
    exact div_ne_zero (neg_ne_zero.mpr o.oddScalar) (pow_ne_zero 8 o.physical.z1)
  have hl : lvN c.physical≠0 := by
    rw [hphys, lvN_transform b.physical o.physical.z1]
    exact div_ne_zero (neg_ne_zero.mpr o.refl) (pow_ne_zero 8 o.physical.z1)
  have hB : (gauge c).B=(denB c.physical)⁻¹ • BN c.physical := by
    have he := BN_binding c.physical u hp
    simp only [physical_A, physical_T, physical_z] at he
    rw [← hY] at he
    change cache (MarkedGraph.rawQ c.A c.T*inv (cache (graphY c.A c.T c.z c.y c.c)))=_
    rw [cache_eq, cache_eq, ← he, mul_assoc, inv_right _ hy, mul_one]
  have hBo : (gauge c).Bo=(denB c.physical*(c.z+1)^2)⁻¹ • ON c.physical := by
    have he := ON_binding c.physical u hp hm ht
    simp only [physical_A, physical_T, physical_z] at he
    rw [← hY] at he
    change cache (had c.physical (MarkedGraph.rawQ c.A c.T)*
      inv (had c.physical (cache (graphY c.A c.T c.z c.y c.c))))=_
    rw [cache_eq, cache_eq, ← he, mul_assoc, inv_right _ hyo, mul_one]
  have hv := gauge_frames_of_coefficients c u hp hF hl hB hBo
  have hV : (gauge c).V=(gauge b).Vo := by
    rw [hv.1, hphys, evenValue_transform b.physical o.physical.z1 o.oddScalar]
    exact (gaugeVo_binding b o).symm
  have hVo : (gauge c).Vo=(gauge b).V := by
    rw [hv.2, hphys, oddValue_transform b.physical o.physical.z1 o.refl]
    exact (gaugeV_binding b o).symm
  have hJ : (gauge c).J=(gauge b).J := rfl
  refine ⟨u, hp, hm, ht, hg, hy, hyo, hF, hl, ?_, ?_⟩
  · rw [hV, hJ]
    exact o.oddFrame
  · rw [hVo, hJ]
    exact o.evenFrame

end
end Brent.Paper2.Nonlinear.Receiving.GraphParityOpen
