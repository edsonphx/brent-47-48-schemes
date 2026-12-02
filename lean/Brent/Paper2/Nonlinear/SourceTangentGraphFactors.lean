import Brent.Paper2.Nonlinear.SourceTangentAtZero

/-! Compact source factors in the constant-root tangent contraction.
The relations are identities in the original two-by-two graph trace,
determinant and boundary denominator. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
open PhysicalSource GraphReflection DonorDivisionBoundary
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def bracketGraph (b : Base K) : K :=
  -hn b*f b*(b.z+2)-8*b.T*(b.z+1)*(b.w+b.z)*G b

def normalizedGraph (b : Base K) : K :=
  b.A*b.w*(b.z+1)*bracketGraph b -
    (4*dn b*(b.z+1)^2-(hn b)^2*(b.z+2)^2)

theorem hn_receiving (b : Base K) :
    hn b = -G b*(b.w+b.z)+b.A*b.w*f b := by
  simp [hn, tr, BN, PhysicalSource.L, G, G0, k, f]
  ring

theorem dn_physical (b : Base K) :
    dn b = -4*b.A*b.T*b.w*(b.w+b.z)*G b := by
  simp [dn, det, BN, PhysicalSource.L, G, G0, k]
  ring

/-- The quartic boundary denominator is the exact residual of the
two compact graph factors. -/
theorem bracket_graph_relation (b : Base K) :
    complementaryDen b*G b*(b.z+2)*(b.w+b.z) -
      b.A*b.w*b.z*bracketGraph b = -F b := by
  unfold complementaryDen bracketGraph F
  rw [hn_receiving, dn_physical]
  ring

theorem boundary_sum (b : Base K) :
    F b*(b.z+1)+lvN b =
      b.z*(4*dn b*(b.z+1)^2-(hn b)^2*(b.z+2)^2) := by
  unfold lvN F
  ring

/-- The normalized polar coefficient contains no division by `F`. -/
theorem normalized_graph_relation (b : Base K) :
    b.z*normalizedGraph b =
      (b.z+1)*complementaryDen b*G b*(b.z+2)*(b.w+b.z)-lvN b := by
  have h := bracket_graph_relation b
  have hU := boundary_sum b
  unfold normalizedGraph
  linear_combination -(b.z+1)*h+hU

end Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero
