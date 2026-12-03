import Brent.Paper2.Ambient.MarkedLabels
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Reconstructed from the public corrected raw factors and the
actual DPS48 table. The entrywise identities below are the
certificate; no projective matching heuristic is trusted. -/
namespace Brent.Paper2.Ambient.MarkedEmbedding

def E1 : Matrix (Fin 16) (Fin 8) Rat :=
  !![0,0,1/32,1/32,-1/16,-1/32,-1/16,-1/32;
    -1/16,0,-1/32,-1/32,1/16,1/32,1/16,-1/32;
    1/32,-1/32,1/32,0,-1/32,-1/32,-1/16,1/32;
    1/32,1/32,-1/32,0,-1/32,-1/32,0,-1/32;
    0,0,1/32,1/32,0,1/32,-1/16,1/32;
    -1/16,0,-1/32,-1/32,0,1/32,1/16,-1/32;
    1/32,-1/32,1/32,1/16,-1/32,1/32,-1/16,1/32;
    1/32,1/32,-1/32,0,1/32,-1/32,0,1/32;
    0,1/16,1/32,1/32,-1/16,-1/32,-1/16,-1/32;
    0,0,-1/32,-1/32,1/16,1/32,1/16,-1/32;
    1/32,1/32,1/32,0,-1/32,-1/32,0,1/32;
    -1/32,1/32,1/32,1/16,-1/32,-1/32,-1/16,-1/32;
    0,1/16,-1/32,-1/32,0,-1/32,1/16,-1/32;
    0,0,1/32,1/32,0,-1/32,-1/16,1/32;
    1/32,1/32,-1/32,0,-1/32,-1/32,0,-1/32;
    -1/32,1/32,-1/32,0,1/32,1/32,1/16,-1/32]

def L1 : Matrix (Fin 8) (Fin 16) Rat :=
  !![-16,0,0,16,0,-16,0,-16,0,0,0,0,0,0,0,0;
    0,-16,-16,0,16,0,-16,0,0,0,0,0,0,0,0,0;
    0,-16,-16,-16,0,-16,-16,-16,0,0,0,0,0,0,0,0;
    16,0,-16,-16,-16,0,16,16,0,0,0,0,0,0,0,0;
    0,16,0,0,0,-16,0,0,0,0,0,0,0,0,0,0;
    -16,0,0,16,16,0,0,-16,0,0,0,0,0,0,0,0;
    0,-16,-16,-16,-16,0,0,0,0,0,0,0,0,0,0,0;
    0,-16,0,-16,0,16,0,16,0,0,0,0,0,0,0,0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem left_inverse1_entries : ∀ i j : Fin 8,
    (L1*E1) i j=(1 : Matrix (Fin 8) (Fin 8) Rat) i j := by decide +kernel

theorem left_inverse1 : L1*E1=1 := Matrix.ext left_inverse1_entries

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem factor_binding1 : ∀ s : Fin 16, ∀ i : Fin 16,
    scale1 s * (E1.mulVec (fun j => ActualCore.markFactor (s,Mode.v,j))) i =
      (dps48 Rat).w (labels s) (entry i) := by decide +kernel

end Brent.Paper2.Ambient.MarkedEmbedding
