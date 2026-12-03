import Brent.Paper2.Spectral.Marked.PhysicalPoint

/-! Independently reconstructed pivot chart at the original marked
point. These are NOT the archived u=1 relative-anchor row selections.
There are 172 retained equations and 84 omitted graded equations. -/
namespace Brent.Paper2.Spectral.MarkedPhysical
open PhysicalChart

def selectedRows : Fin 172 → Fin 256 := ![6,11,16,18,21,23,24,26,29,31,32,33,34,35,37,39,42,43,44,45,46,47,48,50,53,55,56,58,61,63,64,66,68,69,70,71,72,74,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,103,104,105,106,107,109,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,143,144,146,149,151,152,154,157,159,162,163,164,165,166,167,168,169,170,171,173,175,176,178,181,183,184,186,189,191,192,193,194,195,196,198,200,201,202,203,204,206,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,225,227,228,229,230,231,233,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255]
def selectedCols : Fin 172 → Fin 176 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,168,169,170,171,172,173]
def omittedRows : Fin 84 → Fin 256 := ![0,1,2,3,4,5,7,8,9,10,12,13,14,15,17,19,20,22,25,27,28,30,36,38,40,41,49,51,52,54,57,59,60,62,65,67,73,75,100,102,108,110,129,130,131,132,133,134,135,136,137,138,139,140,141,142,145,147,148,150,153,155,156,158,160,161,172,174,177,179,180,182,185,187,188,190,197,199,205,207,224,226,232,234]

theorem selectedRows_inj : Function.Injective selectedRows := by decide
theorem selectedCols_inj : Function.Injective selectedCols := by decide
theorem omittedRows_inj : Function.Injective omittedRows := by decide
theorem row_partition : ∀ e : Fin 256,
    (∃ i, selectedRows i=e) ↔ ¬ ∃ j, omittedRows j=e := by decide

def minorQ : Matrix (Fin 172) (Fin 172) Rat :=
  (jacobian marked).submatrix selectedRows selectedCols

/-- A rational matrix reduced entrywise at a prime, with denominator
units checked separately. -/
def reduceRat (p : Nat) (q : Rat) : ZMod p :=
  (q.num : ZMod p)/(q.den : ZMod p)

def minorF : Matrix (Fin 172) (Fin 172) (ZMod 3943) :=
  minorQ.map (reduceRat 3943)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem good_denominators : ∀ i j : Fin 172,
    ((minorQ i j).den : ZMod 3943)≠0 := by decide +kernel

end Brent.Paper2.Spectral.MarkedPhysical
