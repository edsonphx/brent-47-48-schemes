import Brent.Paper2.Data.C5

/-! Table C5 from Tomar, Local optimality of rank-47 schemes for 4x4
matrix multiplication over F2, Hexagon 2611.00375v2, Appendix A, Table 6.
CC BY 4.0; source: https://hexagonmath.org/api/v1/works/2611.00375v2/source?path=main.tex
Canonical SHA-256 for the complete five-column numeric table: c8755690828104be6864272f77c4ae8cbcb2bd8c6c3c984f21f6c39482b1667e.
These are literal source coefficients, not a fingerprint match. -/
namespace Brent.Paper2.SymmetryClassification.TomarAppendix.C5

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def cyclicRows : Array Nat := #[
  1, 1, 1,
  8192, 8722, 120,
  38912, 45698, 45056,
  2048, 6280, 45060,
  560, 17010, 2816,
  49262, 512, 10320,
  38206, 17024, 10304,
  38157, 8, 4096,
  17664, 19844, 28672,
  36923, 2, 16,
  17920, 17540, 30720,
  43008, 8834, 45120,
  36992, 45704, 208,
  256, 19853, 4,
  1335, 4, 256,
  39728, 17026, 64,
  8240, 17012, 112,
  4, 256, 32005,
  576, 17476, 3840,
  40968, 8706, 45256,
  49160, 32904, 41176,
  30000, 17028, 2048,
  16384, 33160, 28680,
  49280, 33416, 8400,
  8288, 16964, 2160,
  64, 16708, 3330,
  42510, 128, 14400,
  1344, 19848, 3328,
  3076, 2184, 27908,
  3246, 16384, 10560,
  18432, 34952, 61440,
  2, 16, 2931,
  50, 17014, 2930,
  98, 16452, 2674,
  8, 4096, 45273,
  3136, 18568, 11520,
  1540, 17412, 31748,
  512, 17428, 2820,
  4096, 45707, 8,
  8320, 8738, 240,
  162, 546, 2914,
  672, 16930, 2880,
  38352, 17032, 8192,
  128, 4642, 210,
  16, 17015, 2,
  36872, 45706, 45272,
  1284, 19852, 32004
]

def directEntry (k : Nat) : Int :=
  let s := k / 48
  let m := (k % 48) / 16
  let a := k % 16
  let b := if m = 2 then 4 * (a % 4) + a / 4 else a
  if (cyclicRows.getD (3*s+m) 0).testBit b then 1 else 0

def directTable : Array Int := (List.range 2256).toArray.map directEntry

theorem table_binding : directTable = c5Table := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.TomarAppendix.C5
