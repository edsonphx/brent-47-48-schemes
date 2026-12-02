import Brent.Paper2.Nonlinear.Agent25SpectralCofactor

/-! Both normalized traces, in any receiving coefficient ring.
The field identities are mapped coefficient by coefficient, not
inferred from a dense set of field-valued points of the cubic. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent25SpectralTrace
open PhysicalSource CubicBalance SourceAlternating ActualCrossReduction
open ActualCrossSpectralRows ActualMixedCubic ActualSpectralTrace
open PhysicalReference (refR refU refJ0 refJ1 rulingRatio)
open scoped BigOperators
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

theorem root_relation {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    l+m+cg b.physical+rulingRatio b*(l*m+b.A)=0 := by
  have hp : rulingRatio b*Receiving.ruling b (gauge b) 0=
      Receiving.ruling b (gauge b) 1 := by
    unfold rulingRatio
    exact div_mul_cancel₀ _ o.p0
  rw [o.sum,o.prod]
  calc
    _ = v.u*(rulingRatio b*Receiving.ruling b (gauge b) 0-
      Receiving.ruling b (gauge b) 1) := by ring
    _ = 0 := by rw [hp,sub_self,mul_zero]

theorem mixed_trace {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hO : (Om b.physical).det≠0) :
    traceDiff (refU b m*refJ0 b l)=0 := by
  obtain ⟨ha,hc⟩ := Agent25SpectralCofactor.physical_cofactor_closure o
  exact SpectralCofactorTraceBinding.ruling_trace b o.graph.physical
    (donorRefUnit b o.graph.physical o.donor)
    (ActualRulingRatio.cgDen_ne b o.graph) o.r hO l m (rulingRatio b)
    o.refL o.refR o.gramR ha hc (root_relation o)

def traceGap (M : ActualCrossQuotient.Mat8 A) : A :=
  Matrix.trace (CrossPolynomialOperator.block M 0)-
    Matrix.trace (CrossPolynomialOperator.block M 1)

theorem gap_map (f : K →+* A) (M : M8 (K:=K)) :
    traceGap (M.map f)=f (traceDiff M) := by
  unfold traceGap traceDiff
  rw [map_sub]
  simp [Matrix.trace,Matrix.diag,CrossPolynomialOperator.block,block,
    Matrix.map_apply,map_sum]

theorem gap_add (M N : ActualCrossQuotient.Mat8 A) :
    traceGap (M+N)=traceGap M+traceGap N := by
  unfold traceGap
  change Matrix.trace (CrossPolynomialOperator.block M 0+CrossPolynomialOperator.block N 0)-
    Matrix.trace (CrossPolynomialOperator.block M 1+CrossPolynomialOperator.block N 1)=_
  rw [Matrix.trace_add,Matrix.trace_add]
  ring

theorem gap_smul (a : A) (M : ActualCrossQuotient.Mat8 A) :
    traceGap (a • M)=a*traceGap M := by
  unfold traceGap
  change Matrix.trace (a • CrossPolynomialOperator.block M 0)-
    Matrix.trace (a • CrossPolynomialOperator.block M 1)=_
  rw [Matrix.trace_smul,Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

theorem normalized_trace (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hO : (Om b.physical).det≠0) (c d : A) :
    traceGap (referenceH f b m d*referenceJ f b l c)=0 := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  unfold referenceH referenceJ
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    gap_add,gap_smul,← Matrix.map_mul,gap_map]
  rw [receiver_trace b o.graph.physical l m o.refL,
    receiver_J1_trace b o.graph.physical hd hc o.r l m o.refL o.gramL,
    mixed_J1_trace b o.graph.physical hd hc o.r l m
      o.refL o.refR o.gramL o.gramR,
    mixed_trace o hO]
  simp

theorem normalized_traces (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hO : (Om b.physical).det≠0) (c d : A) :
    traceGap (referenceH f b m d*referenceJ f b l c)=0 ∧
    traceGap (referenceH f b l c*referenceJ f b m d)=0 :=
  ⟨normalized_trace f o hO c d,normalized_trace f o.swapped hO d c⟩

end Brent.Paper2.Nonlinear.Receiving.Agent25SpectralTrace
