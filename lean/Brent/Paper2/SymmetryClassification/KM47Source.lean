import Brent.Paper2.Data.KM47

/-! Source-coefficient binding for Moosbauer's original binary 47-term
expression file. The row-major cyclic bitmasks below are decoded from
jakobmoosbauer/flips @ e31a0a0f0d2577cee5da047ca7dcae0c61992e40,
solutions/444-47-mod2.exp, Git blob 71d7ebf63d609ff8d441ca313a5ad83e889206ac.
SHA-256: 3f7d141d494a93fd4a674bae2a31e96e413a8eaa05a224d986afd98641e8051e.
The external-byte-to-literal link is independently replayable by
verification/symmetry_classification_km47_source_binding.py. -/
namespace Brent.Paper2.SymmetryClassification.KM47Source

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Original term order; the third factor is in cyclic convention. -/
def cyclicRows : Array Nat := #[
  8, 60910, 47784,
  28744, 28006, 48040,
  53248, 14515, 32776,
  1033, 771, 17748,
  39072, 25273, 20136,
  24576, 28086, 2048,
  1024, 3795, 18776,
  345, 514, 17476,
  21514, 3536, 19800,
  39104, 45753, 544,
  20480, 15843, 17752,
  2048, 49683, 19112,
  1802, 528, 17745,
  1849, 521, 514,
  73, 776, 4866,
  28750, 2816, 4352,
  21002, 544, 17472,
  2128, 4627, 18020,
  1887, 512, 273,
  3328, 531, 16388,
  63648, 37561, 2184,
  13322, 2992, 2056,
  13, 768, 4097,
  36864, 26803, 18088,
  20488, 12339, 35224,
  1952, 537, 17922,
  1792, 543, 17239,
  80, 4638, 17751,
  9, 782, 18007,
  6, 3328, 256,
  37888, 2227, 19464,
  96, 25193, 512,
  28832, 37401, 10920,
  22528, 12819, 19656,
  10, 3552, 19544,
  28712, 37529, 8736,
  40608, 697, 17408,
  160, 25113, 19624,
  36928, 47283, 35496,
  4168, 45243, 34952,
  1881, 527, 18263,
  208, 4633, 8194,
  88, 4625, 9009,
  28682, 2944, 6408,
  1536, 735, 1024,
  28672, 28134, 45992,
  64, 25966, 47528
]

/-- Transpose only the third factor, to match the ordered Brent convention. -/
def directEntry (k : Nat) : Int :=
  let s := k / 48
  let m := (k % 48) / 16
  let a := k % 16
  let b := if m = 2 then 4 * (a % 4) + a / 4 else a
  if (cyclicRows.getD (3*s+m) 0).testBit b then 1 else 0

def directTable : Array Int := (List.range 2256).toArray.map directEntry

theorem table_binding : directTable = km47Table := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.KM47Source
