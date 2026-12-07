import Brent.Paper2.Nonlinear.ActualRulingRatio
import Brent.Paper2.Nonlinear.RulingSourceEta

/-! The original eta denominator is forced to be nonzero by the existing
ruling pivot. Its vanishing kills the common source square in both actual
donor remainders and hence the entire original ruling vector. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalEtaUnits
open PhysicalSource SourceAlternating RulingDeterminant ActualRulingRatio
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The implication includes singular eta denominators: no eta factor
or ruling-matrix determinant is cancelled. -/
theorem ruling_zero_of_eta_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (hc : cgDen b.physical≠0)
    (he : EtaDivisionData.etaDen b.physical=0) :
    ruling b (gauge b)=0 := by
  have hcommon : common b.physical=0 := by
    simp only [common,sourceSquareRoot_eq_etaDen,he,zero_pow (by decide : 2≠0),
      mul_zero]
  have h₀ : remainder0 b.physical=0 := by
    rw [remainder0_factor,hcommon,zero_mul]
  have h₁ : remainder1 b.physical=0 := by
    rw [remainder1_factor,hcommon,zero_mul]
  have hu : (cgDen b.physical)^3*DonorAlgebra.delta b.physical≠0 :=
    mul_ne_zero (pow_ne_zero 3 hc) hδ
  have e₀ := remainder_actual0 b u hδ hc
  have e₁ := remainder_actual1 b u hδ hc
  rw [h₀] at e₀
  rw [h₁] at e₁
  have q₀ : quarticRemainder b 0=0 :=
    (mul_eq_zero.mp e₀.symm).resolve_left hu
  have q₁ : quarticRemainder b 1=0 :=
    (mul_eq_zero.mp e₁.symm).resolve_left hu
  have hq : quarticRemainder b=0 := by
    ext i
    fin_cases i
    · exact q₀
    · exact q₁
  unfold ruling
  rw [hq,Matrix.mulVec_zero]

theorem etaDen_nonzero (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (hc : cgDen b.physical≠0)
    (hp : ruling b (gauge b) 0≠0) :
    EtaDivisionData.etaDen b.physical≠0 := by
  intro he
  apply hp
  exact congrFun (ruling_zero_of_eta_zero b u hδ hc he) 0

/-- This is the denominator of the unchanged archived correction. -/
theorem archived_denominator_nonzero (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (hc : cgDen b.physical≠0)
    (hp : ruling b (gauge b) 0≠0) :
    EtaArchive.denominator b.physical.A b.physical.T b.physical.s b.physical.r
      b.physical.z b.physical.w≠0 := by
  rw [EtaDivisionData.etaDen_binding]
  exact etaDen_nonzero b u hδ hc hp

end Brent.Paper2.Nonlinear.Receiving.PhysicalEtaUnits
