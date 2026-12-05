import Brent.Paper2.Data.C4

/-! Table C4 from Tomar, Local optimality of rank-47 schemes for 4x4
matrix multiplication over F2, Hexagon 2611.00375v2, Appendix A, Table 6.
CC BY 4.0; source: https://hexagonmath.org/api/v1/works/2611.00375v2/source?path=main.tex
Canonical SHA-256 for the complete five-column numeric table: c8755690828104be6864272f77c4ae8cbcb2bd8c6c3c984f21f6c39482b1667e.
These are literal source coefficients, not a fingerprint match. -/
namespace Brent.Paper2.SymmetryClassification.TomarAppendix.C4

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def cyclicRows : Array Nat := #[
  176, 52396, 7741,
  57186, 835, 39177,
  13107, 64527, 53456,
  39714, 851, 21961,
  144, 7340, 51,
  39236, 4614, 17629,
  65346, 64588, 13104,
  7313, 48140, 13056,
  20565, 24582, 17885,
  8226, 96, 42294,
  65394, 64639, 32493,
  47872, 12371, 5517,
  52428, 27654, 65245,
  52224, 4209, 62822,
  40738, 771, 52416,
  39202, 64595, 16605,
  52289, 64520, 56797,
  12178, 64524, 56589,
  40021, 5894, 21964,
  7329, 52236, 11789,
  52338, 64691, 36864,
  56576, 4721, 61053,
  38041, 22022, 4557,
  13056, 12403, 37008,
  60498, 3260, 12339,
  53405, 5638, 65484,
  8738, 64671, 44605,
  40089, 44038, 4317,
  52304, 7357, 41011,
  80, 7281, 20189,
  11410, 3084, 49152,
  39168, 4691, 153,
  37017, 1542, 204,
  48, 52348, 12336,
  53469, 26118, 61133,
  52380, 7174, 61149,
  39321, 64518, 221,
  44817, 12291, 34077,
  8338, 3244, 61491,
  56640, 4674, 43577,
  8850, 64684, 60989,
  60514, 112, 26102,
  39953, 18179, 39168,
  39970, 64515, 53469,
  17476, 25862, 21965,
  64, 4465, 21958,
  56401, 1799, 52428
]

def directEntry (k : Nat) : Int :=
  let s := k / 48
  let m := (k % 48) / 16
  let a := k % 16
  let b := if m = 2 then 4 * (a % 4) + a / 4 else a
  if (cyclicRows.getD (3*s+m) 0).testBit b then 1 else 0

def directTable : Array Int := (List.range 2256).toArray.map directEntry

theorem table_binding : directTable = c4Table := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.TomarAppendix.C4
