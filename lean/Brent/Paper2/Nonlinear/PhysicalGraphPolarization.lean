import Brent.Paper2.Nonlinear.HomogeneousGraphPolarization
import Brent.Paper2.Nonlinear.ShiftedEvenPencilPolarization
import Brent.Paper2.Nonlinear.DonorEvenPencilDeterminant
import Brent.Paper2.Nonlinear.ReceiverEvenPencilDeterminant
import Brent.Paper2.Nonlinear.RulingGraphDirection

/-! Bind the small graph polarization to the original physical donor and
receiving diagonals. The original boundary ratio and every source variable
are retained. The conclusion is an unconditional polynomial cofactor identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalGraphPolarization
open PhysicalSource GraphReflection DonorDivisionBoundary RulingDeterminant
open DonorReferenceMinors WeightedDiagonalDeterminant EvenPencilMinors
open GraphPolynomialPolarization DiagonalCofactorPolarization
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def weights (b : Base K) : Fin 4 → K :=
  HomogeneousGraphPolarization.weights b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w

def diagonal (b : Base K) (x y : K) : Fin 4 → K :=
  HomogeneousGraphPolarization.diagonal b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w x y

def correction (b : Base K) : Fin 4 → K :=
  HomogeneousGraphPolarization.correction b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w

def pencilMatrix (b : Base K) (x y : K) : M4 (K := K) :=
  shifted (pencil b x y) (weights b) (fun i => mixing b*diagonal b x y i)

def weightedPencil (b : Base K) (x y : K) : M4 (K := K) :=
  Matrix.diagonal (SourceEvenDet.recvWeight b)*
    (x • DonorPolynomial.P b 0+y • DonorPolynomial.P b 1)

def diagonalCorrection (b : Base K) (i : Fin 4) : K :=
  SourceEvenDet.recvWeight b i*DonorPolynomial.graphPoly b 0 i-
    DonorPolynomial.rowWeight b i*SourceEvenDet.recvGraph b 0 i

private theorem entry00_binding (b : Base K) :
    HomogeneousGraphPolarization.entry00 b.A (b.A-b.T) (4*b.T) b.z b.w=BN b 0 0 := by
  simp [HomogeneousGraphPolarization.entry00,HomogeneousGraphParity.lower,
    HomogeneousGraphParity.base,BN,PhysicalSource.L,Matrix.of_apply]
  ring

private theorem entry11_binding (b : Base K) :
    HomogeneousGraphPolarization.entry11 b.A (b.T+1) (4*b.T) b.z b.w=BN b 1 1 := by
  simp [HomogeneousGraphPolarization.entry11,BN,Matrix.of_apply]

private theorem entry10_binding (b : Base K) :
    HomogeneousGraphPolarization.entry10 (b.A-b.T) (b.T+1) b.z b.w=xN b := by
  simp [HomogeneousGraphPolarization.entry10,xN,BN,Matrix.of_apply]

private theorem trace_binding (b : Base K) :
    HomogeneousGraphPolarization.traceNumerator b.A (b.A-b.T) (b.T+1)
      (4*b.T) b.z b.w=hn b := by
  simp only [HomogeneousGraphPolarization.traceNumerator,entry00_binding,entry11_binding,hn,tr]

private theorem determinant_binding (b : Base K) :
    HomogeneousGraphPolarization.determinantNumerator b.A (b.A-b.T) (b.T+1)
      (4*b.T) b.z b.w=dn b := by
  rw [HomogeneousGraphPolarization.determinantNumerator,
    entry00_binding,entry11_binding,entry10_binding]
  exact (RulingDeterminant.determinant_entries b).symm

private theorem reflection_binding (b : Base K) :
    HomogeneousGraphPolarization.reflectionNumerator b.A (b.A-b.T) (b.T+1)
      (4*b.T) b.z b.w=F b := by
  rw [HomogeneousGraphPolarization.reflectionNumerator,determinant_binding,trace_binding]
  simp only [F]
  ring

theorem boundary_numerator_binding (b : Base K) :
    HomogeneousGraphPolarization.boundaryNumerator b.A (b.A-b.T) (b.T+1)
      (4*b.T) b.z b.w=ratioNum b := by
  simp only [HomogeneousGraphPolarization.boundaryNumerator,trace_binding,determinant_binding,
    reflection_binding,entry00_binding,entry11_binding,ratioNum,ellN,alphaN,betaN,aN,bN]

theorem boundary_denominator_binding (b : Base K) :
    HomogeneousGraphPolarization.boundaryDenominator b.A (b.A-b.T) (b.T+1)
      (4*b.T) b.z b.w=ratioDen b := by
  dsimp only [HomogeneousGraphPolarization.boundaryDenominator]
  rw [trace_binding,determinant_binding,reflection_binding,entry10_binding]
  simp only [ratioDen,lvN]
  ring

theorem matrix_factor (b : Base K) (x y : K) :
    weightedPencil b x y=(b.z+1) • pencilMatrix b x y := by
  unfold weightedPencil
  rw [DonorEvenPencilDeterminant.pencil_factor]
  ext i j
  simp only [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,
    DonorEvenPencilDeterminant.reducedPencil,pencilMatrix,shifted,
    DonorEvenPencilDeterminant.weights_eq_homogeneous,
    DonorEvenPencilDeterminant.diagonal_eq_homogeneous,
    ReceiverEvenPencilDeterminant.weights_eq_homogeneous,
    weights,diagonal,HomogeneousGraphPolarization.weights,
    HomogeneousGraphPolarization.diagonal]
  by_cases hij : i=j <;> simp only [hij,if_true,if_false] <;> ring

theorem correction_factor (b : Base K) (i : Fin 4) :
    diagonalCorrection b i=(b.z+1)*(mixing b*correction b i) := by
  fin_cases i <;>
    simp [diagonalCorrection,correction,HomogeneousGraphPolarization.correction,
      HomogeneousGraphParity.donorWeight,HomogeneousGraphParity.donorGraph,
      HomogeneousGraphParity.receiverWeight,HomogeneousGraphParity.receiverGraph,
      HomogeneousGraphParity.graph,HomogeneousGraphParity.base,
      HomogeneousGraphParity.reflected,HomogeneousGraphParity.lower,
      HomogeneousGraphParity.scale,
      DonorPolynomial.graphPoly,DonorPolynomial.rowWeight,
      SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,mixing,
      G,G0,k,f,W,PhysicalSource.L] <;> ring

private theorem weights_flip (b : Base K) : weights (flip b)=weights b := rfl
private theorem diagonal_flip (b : Base K) (x y : K) :
    diagonal (flip b) x y=diagonal b x y := rfl
private theorem correction_flip (b : Base K) : correction (flip b)=correction b := rfl

theorem normalized_cofactor_flip (b : Base K) :
    value (pencilMatrix b (-ratioNum b) (ratioDen b))
      (fun i => mixing b*correction b i)=
    value (pencilMatrix (flip b) (-ratioNum b) (ratioDen b))
      (fun i => mixing (flip b)*correction (flip b) i) := by
  have hq := HomogeneousGraphPolarization.quadric_polar_zero
    b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w (-ratioNum b) (ratioDen b)
  have hc := HomogeneousGraphPolarization.cubic_polar_at_boundary
    b.A (b.A-b.T) (b.T+1) (4*b.T) b.z b.w
  rw [boundary_numerator_binding,boundary_denominator_binding] at hc
  change quadricPolar b.A (b.A-b.T) (b.T+1) (weights b)
    (diagonal b (-ratioNum b) (ratioDen b)) (correction b)=0 at hq
  change cubicPolar b.A (b.A-b.T) (b.T+1) (4*b.T) (-ratioNum b) (ratioDen b)
    (weights b) (diagonal b (-ratioNum b) (ratioDen b)) (correction b)=0 at hc
  have h := ShiftedEvenPencilPolarization.cofactor_difference
    b (-ratioNum b) (ratioDen b) (weights b)
    (diagonal b (-ratioNum b) (ratioDen b)) (correction b)
  rw [hq,hc] at h
  simp only [mul_zero,zero_mul,add_zero,zero_add] at h
  simp only [pencilMatrix,weights_flip,diagonal_flip,correction_flip,
    DonorReferenceDeterminant.mixing_flip]
  have he : (fun i => -mixing b*correction b i)=
      (fun i => -(mixing b*correction b i)) := by
    funext i
    ring
  rw [he,value_neg]
  linear_combination h

/-- The original polynomial cofactor identity, before introducing any inverse
or choosing a nonzero source parameter. -/
theorem physical_cofactor_flip (b : Base K) :
    value (weightedPencil b (-ratioNum b) (ratioDen b)) (diagonalCorrection b)=
    value (weightedPencil (flip b) (-ratioNum b) (ratioDen b))
      (diagonalCorrection (flip b)) := by
  have he (p : Base K) : diagonalCorrection p=
      (fun i => (p.z+1)*(mixing p*correction p i)) := by
    funext i
    exact correction_factor p i
  rw [matrix_factor,matrix_factor,he b,he (flip b),value_scale,value_scale]
  exact congrArg (fun a : K => (b.z+1)^4*a) (normalized_cofactor_flip b)

end Brent.Paper2.Nonlinear.Receiving.PhysicalGraphPolarization
