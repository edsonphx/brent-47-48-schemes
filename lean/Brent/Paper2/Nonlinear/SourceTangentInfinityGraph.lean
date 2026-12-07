import Brent.Paper2.Nonlinear.SourceTangentAtInfinity
import Brent.Paper2.Nonlinear.SourceTangentGraphFactors

/-! The original graph factors at the fixed receiving reference.
These are the dual scalar factors of the two source contractions in
the highest ruled tangent coefficient. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtInfinity

open PhysicalSource GraphReflection DonorDivisionBoundary
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def bracketGraph (b : Base K) : K :=
  -hn b*W b*(b.z+2)+8*b.A*b.T*(b.z+1)*b.w*G b

def normalizedGraph (b : Base K) : K :=
  (b.w+b.z)*(b.z+1)*bracketGraph b+
    (4*dn b*(b.z+1)^2-(hn b)^2*(b.z+2)^2)

theorem hn_reference (b : Base K) :
    hn b = -G b*b.w-W b*(b.w+b.z) := by
  simp [hn, tr, BN, PhysicalSource.L, G, G0, k, W]
  ring

/-- The fixed-reference bracket graph has exactly the original quartic
boundary denominator as its scalar residual. -/
theorem bracket_graph_relation (b : Base K) :
    complementaryInfinity b*G b*(b.z+2)*b.w+
      b.z*(b.w+b.z)*bracketGraph b = -F b := by
  unfold complementaryInfinity SourceTangentAtZero.complementaryDen bracketGraph F
  rw [hn_reference, SourceTangentAtZero.dn_physical]
  ring

theorem normalized_graph_relation (b : Base K) :
    b.z*normalizedGraph b = lvN b-
      (b.z+1)*complementaryInfinity b*G b*(b.z+2)*b.w := by
  have h := bracket_graph_relation b
  have hU := SourceTangentAtZero.boundary_sum b
  unfold normalizedGraph
  linear_combination (b.z+1)*h-hU

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtInfinity
