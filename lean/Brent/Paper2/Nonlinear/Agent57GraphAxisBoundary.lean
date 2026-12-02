import Brent.Paper2.Nonlinear.Agent36GraphClosureEvenJet
import Brent.Paper2.Nonlinear.ActualBoundaryCorrection

/-! Exact elimination of the eta correction on the graph pure axis.
The identity concerns the coefficient itself, not its evaluation at
the distinguished diagonal point. No rank or derivative assumption. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent57GraphAxis
open PhysicalSource ActualNumerators ActualDonorCancellation
open ActualDonorDivision DonorDivisionActualCoefficients
open Agent26CrossBoundary ActualCrossReduction ActualCubic
open PhysicalReference (refR refU refJ0 refJ1)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def boundaryNumerator (b : GraphBase K) (m : K) (h : Fin 2) : M8 :=
  (m*Ea b-Ec b) • R b.physical (oddIndex h)+m • Ba b h-Bc b h

theorem graph_axisT (b : GraphBase K) (a d l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hQ : (Q b).det≠0) (h : Fin 2) :
    axisT b ⟨0,a,d⟩ l m h =
      ((m*Ea b-Ec b)/(m-l)) • R b.physical (oddIndex h)+
        (m-l)⁻¹ • (m • Ba b h-Bc b h) := by
  unfold axisT oddCoefficient
  rw [← tf_fullMix, boundary_L _ a d hQ, one_mul, mixLeft_scalar,
    left_matrix, Agent36GraphClosure.graph_root_right b l m hs hp,
    zero_smul,add_zero,fullMix_smul,fullMix_sub,fullMix_smul] <;> rfl

theorem graph_axisT_clear (b : GraphBase K) (a d l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hQ : (Q b).det≠0) (hne : l≠m) (h : Fin 2) :
    (m-l) • axisT b ⟨0,a,d⟩ l m h=boundaryNumerator b m h := by
  have hgap : m-l≠0 := sub_ne_zero.mpr hne.symm
  rw [graph_axisT b a d l m hs hp hQ h,smul_add,smul_smul,smul_smul,
    mul_inv_cancel₀ hgap,one_smul]
  rw [show (m-l)*((m*Ea b-Ec b)/(m-l))=m*Ea b-Ec b by
    field_simp [hgap]]
  unfold boundaryNumerator
  abel

/-- The cleared graph axis uses only the frozen boundary matrices.
In particular neither the eta denominator nor a derivative is needed. -/
theorem graph_axis_reduction (b : GraphBase K) (a d l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hQ : (Q b).det≠0) (hne : l≠m)
    (hq : (chartCoeff b l m).ccd≠0) (h : Fin 2) :
    ((m-l)*(chartCoeff b l m).ccd) • leftMatrix b ⟨0,a,d⟩ l m h 0 =
      ((m-l)*(chartCoeff b l m).ccd) •
        CommutatorIdentities.cross (refR b m) (refJ1 b l)
          (R b.physical (oddIndex h))+
      (chartCoeff b l m).ccd •
        CommutatorIdentities.cross (refR b m) (refJ0 b l)
          (boundaryNumerator b m h)-
      (chartCoeff b l m).c •
        CommutatorIdentities.cross (refU b m) (refJ1 b l)
          (boundaryNumerator b m h) := by
  have ht := graph_axisT_clear b a d l m hs hp hQ hne h
  rw [← ht,← smul_smul,left_axis_clear b _ l m h hq]
  simp only [axisLinear,axisCubic,CommutatorIdentities.cross,
    Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_add,smul_smul]
  module

theorem graph_axis_independent (b : GraphBase K) (a d a' d' l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hQ : (Q b).det≠0) (h : Fin 2) :
    leftMatrix b ⟨0,a,d⟩ l m h 0=
      leftMatrix b ⟨0,a',d'⟩ l m h 0 := by
  have ht : axisT b ⟨0,a,d⟩ l m h=axisT b ⟨0,a',d'⟩ l m h := by
    rw [graph_axisT b a d l m hs hp hQ h,
      graph_axisT b a' d' l m hs hp hQ h]
  rw [left_axis,left_axis]
  simp only [axisLinear,axisCubic,ht]

end
end Brent.Paper2.Nonlinear.Receiving.Agent57GraphAxis
