import Brent.Paper2.Ambient.MarkedLabels
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Reconstructed from the public corrected raw factors and the
actual DPS48 table. The entrywise identities below are the
certificate; no projective matching heuristic is trusted. -/
namespace Brent.Paper2.Ambient.MarkedEmbedding

def E2 : Matrix (Fin 16) (Fin 8) Rat :=
  !![-1,-2,1,-1,2,2,-1,-1;
    -1,-2,-1,-1,0,-2,-1,-1;
    -1,0,1,-1,2,2,1,1;
    -1,0,-1,-1,0,-2,1,1;
    -1,2,1,1,0,2,1,1;
    -1,2,-1,1,-2,-2,1,1;
    -1,0,1,1,0,2,3,-1;
    -1,0,3,1,2,6,3,-1;
    1,2,-1,-1,-2,-2,1,1;
    1,-2,1,-1,0,-2,-3,-3;
    1,0,-1,-1,-2,-2,-1,-1;
    1,0,1,-1,0,-2,-1,-1;
    1,-2,-1,-1,0,-2,-3,1;
    -3,2,1,3,2,6,5,1;
    1,0,-1,-1,0,-2,-1,-1;
    1,0,1,-1,-2,-2,-1,-1]

def L2 : Matrix (Fin 8) (Fin 16) Rat :=
  !![0,-1/2,0,0,-1/2,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,0,0,-1/2,0,0,0,0,0,-1/2,0,0,0;
    -1/2,0,1/2,0,1/2,0,1/2,0,0,1/2,0,0,1/2,0,0,0;
    -1/2,0,0,0,0,0,0,0,-1/2,0,0,0,0,0,0,0;
    -1/2,0,1/2,0,-1/2,0,-1/2,0,-1/2,0,0,0,-1/2,0,0,0;
    3/4,-1/4,-1/2,0,0,0,0,0,1/4,-1/4,0,0,0,0,0,0;
    -1/4,0,1/4,0,-1/4,0,1/4,0,0,0,0,0,0,0,0,0;
    -1/4,0,1/4,0,1/4,0,1/4,0,0,0,0,0,1/2,0,0,0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem left_inverse2_entries : ∀ i j : Fin 8,
    (L2*E2) i j=(1 : Matrix (Fin 8) (Fin 8) Rat) i j := by decide +kernel

theorem left_inverse2 : L2*E2=1 := Matrix.ext left_inverse2_entries

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem factor_binding2 : ∀ s : Fin 16, ∀ i : Fin 16,
    scale2 s * (E2.mulVec (fun j => ActualCore.markFactor (s,Mode.w,j))) i =
      (dps48 Rat).u (labels s) (entry i) := by decide +kernel

end Brent.Paper2.Ambient.MarkedEmbedding
