import Brent.Paper2.Spectral.PhysicalChart

/-! Exact rational interpolation of the six remaining slices from the
public eigenvalue tables. Both groups use the same two nonzero polynomial
coefficient rows. Every slice entry is checked against the original
ordered aggregate; no fitted modular coefficient is used. -/
namespace Brent.Paper2.Spectral.MarkedPhysical
open PhysicalChart MarkedSpectral

def evenCoeff : Fin 4 → Rat := ![88/105,-208/135,104/135,-64/945]
def oddCoeff : Fin 4 → Rat := ![37/840,-9/40,1/5,-2/105]

def coefficients (g : G) (l : Fin 6) (j : Fin 4) : Rat :=
  if retained g l=refIndex g+1 then evenCoeff j
  else if retained g l=genIndex g+1 then oddCoeff j else 0

def point (g : G) (i : V) : Rat :=
  if i.val<32 then
    (if g=0 then ref0 else ref1) (row (Fin.ofNat 32 i.val)) (col 0 (Fin.ofNat 32 i.val))
  else if i.val<64 then
    (if g=0 then generator0 else generator1) (row (Fin.ofNat 32 (i.val-32)))
      (col 1 (Fin.ofNat 32 (i.val-32)))
  else coefficients g (Fin.ofNat 6 ((i.val-64)/4)) (Fin.ofNat 4 (i.val-64))

def marked (i : Fin 176) : Rat :=
  point (Fin.ofNat 2 (i.val/88)) (Fin.ofNat 88 i.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_slice_entries : ∀ g : G, ∀ k i j : I,
    slice g (pair marked g) k i j =
      (if g=0 then slice0 k else slice1 k) i j := by decide +kernel

end Brent.Paper2.Spectral.MarkedPhysical
