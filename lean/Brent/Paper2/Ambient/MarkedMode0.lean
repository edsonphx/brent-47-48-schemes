import Brent.Paper2.Ambient.MarkedLabels
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Reconstructed from the public corrected raw factors and the
actual DPS48 table. The entrywise identities below are the
certificate; no projective matching heuristic is trusted. -/
namespace Brent.Paper2.Ambient.MarkedEmbedding

def E0 : Matrix (Fin 16) (Fin 8) Rat :=
  !![-1,0,-1,-1,0,1,-1,1;
    1,1,0,0,-1,-1,1,-1;
    1,1,1,1,0,-1,1,-1;
    1,0,1,1,0,-1,1,-1;
    -1,-1,0,-1,0,1,-1,1;
    0,0,0,-1,0,1,-1,1;
    1,1,0,1,0,-1,1,-1;
    0,0,0,0,0,1,-1,1;
    0,0,0,1,1,-1,0,-1;
    0,0,-1,0,0,0,0,-1;
    0,0,-1,0,0,0,0,-1;
    -1,0,-1,-1,0,1,0,1;
    1,0,0,0,0,0,0,-1;
    0,0,0,0,0,1,0,1;
    0,0,0,0,0,0,0,1;
    0,0,0,0,0,1,0,1]

def L0 : Matrix (Fin 8) (Fin 16) Rat :=
  !![-1,0,-1,0,-1,1,0,0,0,0,0,0,0,0,0,0;
    1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0;
    0,-1,0,0,-1,1,0,-1,0,0,0,0,0,0,0,0;
    0,-1,1,0,0,0,0,0,-1,1,0,0,0,0,0,0;
    0,-1,0,0,-1,0,0,-1,-1,0,0,0,0,0,0,0;
    0,0,-1,0,-1,0,0,0,0,-1,0,0,0,0,0,0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem left_inverse0_entries : ∀ i j : Fin 8,
    (L0*E0) i j=(1 : Matrix (Fin 8) (Fin 8) Rat) i j := by decide +kernel

theorem left_inverse0 : L0*E0=1 := Matrix.ext left_inverse0_entries

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem factor_binding0 : ∀ s : Fin 16, ∀ i : Fin 16,
    scale0 s * (E0.mulVec (fun j => ActualCore.markFactor (s,Mode.u,j))) i =
      (dps48 Rat).v (labels s) (entry i) := by decide +kernel

end Brent.Paper2.Ambient.MarkedEmbedding
