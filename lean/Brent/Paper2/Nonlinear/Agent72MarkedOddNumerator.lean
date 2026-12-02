import Brent.Paper2.Nonlinear.Agent66CompletionSingleAxis
import Brent.Paper2.Nonlinear.Agent65CyclicClosure

/-! Exact denominator-cleared marked odd numerator over the original
formal source. The companion root occurs only to degree one.
This is a physical identity, not an assertion of vanishing. -/
namespace Brent.Paper2.Nonlinear.Agent72MarkedOdd
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils Agent33MarkedDescentChart
open Agent33MarkedDescentFinal
open Residual Receiving
open Receiving.ActualCrossQuotient
open ActualReceiverRemainder (value iRef)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

def B : FM := value 2*inv iRef
def C : FM := value 3*inv iRef
def adjNorm : FM := normMatrix.adjugate
def defect0 : FM := B*Z*adjNorm*C-C*Z*adjNorm*B
def defect1 : FM := B*adjNorm*C-C*adjNorm*B
def markedNumerator : M :=
  defect0.map inclusion+emm • defect1.map inclusion

theorem B_binding : B.map inclusion=V 2*Fref := by
  unfold B V Fref Iref
  rw [Matrix.map_mul,inv_map] <;> rfl

theorem C_binding : C.map inclusion=V 3*Fref := by
  unfold C V Fref Iref
  rw [Matrix.map_mul,inv_map] <;> rfl

theorem normScalar_nonzero : inclusion normMatrix.det≠0 := by
  intro h
  exact norm_nonzero (inclusion_injective (by simpa using h))

theorem normAdj_binding :
    adjNorm.map inclusion=inclusion normMatrix.det • (inv normMatrix).map inclusion := by
  rw [adjNorm,ActualReceiverRemainder.adj_eq_scaled _ norm_nonzero,smul_map]

theorem cleared_inverse :
    inclusion normMatrix.det • inv (A+ell • (1 : M))=
      (A+emm • (1 : M))*adjNorm.map inclusion := by
  rw [Agent48WeightedCyclicity.inverse_pencil,normAdj_binding,Matrix.mul_smul]

theorem pencil_binding : Hl*Fref=A+ell • (1 : M) := by
  rw [← even_binding.1,Matrix.add_mul,Matrix.smul_mul,
    show V 1*Fref=1 from inv_right _ Iref_nonzero,← A_binding]

theorem normalized_inverse :
    Iref*Jl=ql • inv (A+ell • (1 : M)) := by
  have h : (A+ell • (1 : M))*(Iref*Jl)=ql • (1 : M) := by
    rw [← pencil_binding]
    calc
      _ = Hl*(Fref*Iref)*Jl := by noncomm_ring
      _ = _ := by rw [show Fref*Iref=1 from inv_left _ Iref_nonzero,
          mul_one,inverse_left.1]
  calc
    _ = inv (A+ell • (1 : M))*((A+ell • (1 : M))*(Iref*Jl)) := by
      rw [← mul_assoc,inv_left _ Aell_nonzero,one_mul]
    _ = _ := by rw [h,Matrix.mul_smul,mul_one]

theorem odd_binding (h : Fin 2) :
    N h*Fref=qoActual • (V (ActualNumerators.oddIndex h)*Fref) := by
  rw [odd_binding_actual,Matrix.smul_mul]

theorem triple_binding (X Y : M) :
    (X*Fref)*(Iref*Jl)*(Y*Fref)=(X*Jl*Y)*Fref := by
  calc
    _ = (X*(Fref*Iref)*Jl*Y)*Fref := by noncomm_ring
    _ = _ := by rw [show Fref*Iref=1 from inv_left _ Iref_nonzero,mul_one]

theorem numerator_expansion :
    markedNumerator=
      B.map inclusion*((A+emm • (1 : M))*adjNorm.map inclusion)*C.map inclusion-
      C.map inclusion*((A+emm • (1 : M))*adjNorm.map inclusion)*B.map inclusion := by
  simp only [markedNumerator,defect0,defect1,Matrix.map_mul,sub_map,← A,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,mul_assoc]
  module

theorem marked_odd_exact :
    inclusion normMatrix.det • (CommutatorIdentities.odd (N 0) (N 1) Jl*Fref)=
      (qoActual*ql*qoActual) • markedNumerator := by
  have h0 : N 0*Fref=qoActual • B.map inclusion := by
    rw [B_binding]
    simpa [ActualNumerators.oddIndex] using odd_binding 0
  have h1 : N 1*Fref=qoActual • C.map inclusion := by
    rw [C_binding]
    simpa [ActualNumerators.oddIndex] using odd_binding 1
  have hc :
      CommutatorIdentities.odd (N 0) (N 1) Jl*Fref=
      (N 0*Fref)*(Iref*Jl)*(N 1*Fref)-
        (N 1*Fref)*(Iref*Jl)*(N 0*Fref) := by
    rw [triple_binding,triple_binding,CommutatorIdentities.odd,Matrix.sub_mul]
  rw [hc,h0,h1,normalized_inverse,numerator_expansion,← cleared_inverse]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_sub]
  module

theorem marked_odd_iff_numerator :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 ↔ markedNumerator=0 := by
  constructor
  · intro h
    have he := marked_odd_exact
    rw [h,zero_mul,smul_zero] at he
    apply cancel_scalar _ (mul_ne_zero (mul_ne_zero qo_nonzero ql_nonzero) qo_nonzero)
      _ _
    rw [smul_zero]
    exact he.symm
  · intro h
    have he := marked_odd_exact
    rw [h,smul_zero] at he
    have hz : CommutatorIdentities.odd (N 0) (N 1) Jl*Fref=0 := by
      apply cancel_scalar _ normScalar_nonzero _ _
      rw [smul_zero]
      exact he
    have he' := congrArg (fun X : M => X*Iref) hz
    simpa only [mul_assoc,show Fref*Iref=1 from inv_left _ Iref_nonzero,
      mul_one,zero_mul] using he'

/-- Two exact coefficient matrices suffice; their physical
vanishing is not established here. -/
theorem marked_odd_of_coefficients (h0 : defect0=0) (h1 : defect1=0) :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 := by
  apply marked_odd_iff_numerator.mpr
  simp [markedNumerator,h0,h1,Matrix.map_zero]

end
end Brent.Paper2.Nonlinear.Agent72MarkedOdd
