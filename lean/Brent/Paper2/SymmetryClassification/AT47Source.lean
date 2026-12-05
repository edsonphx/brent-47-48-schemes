import Brent.Paper2.Data.AT47

/-! AlphaTensor's original binary 4,4,4 NPZ entry. Pinned revision
1949163da3bef7e3eb268a3ac015fd1c2dbfc767; archive SHA-256 70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da.
The 141 raw masks use the source's ordered cyclic factors. The independent
byte-to-literal replay verifies the archive and NPY layout. -/
namespace Brent.Paper2.SymmetryClassification.AT47Source

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def cyclicRows : Array Nat := #[
  4, 256, 19,
  100, 2192, 4098,
  84, 1029, 258,
  68, 3477, 2,
  1, 1, 261,
  257, 923, 4,
  1281, 770, 20,
  871, 144, 4096,
  12290, 69, 264,
  24578, 800, 24,
  8194, 885, 8,
  12375, 5, 256,
  25863, 768, 16,
  4096, 12358, 3080,
  36872, 12290, 3288,
  32776, 29698, 3240,
  769, 152, 4100,
  39432, 12288, 34000,
  2568, 12320, 49364,
  2056, 47136, 49252,
  32, 22720, 40962,
  168, 20544, 43778,
  49160, 21504, 2984,
  49240, 1024, 800,
  18472, 22560, 32800,
  1024, 39426, 100,
  136, 53320, 42498,
  152, 36872, 30210,
  27144, 32, 32912,
  49320, 20480, 35616,
  8, 4096, 31711,
  3080, 38912, 28772,
  4368, 14, 1024,
  12456, 64, 35072,
  34944, 57344, 33824,
  3176, 2048, 12320,
  17472, 3584, 32,
  8736, 224, 32768,
  2, 16, 4105,
  3224, 36864, 29728,
  16384, 22048, 168,
  16, 37900, 1538,
  920, 8, 21504,
  4744, 12360, 33792,
  512, 12456, 49156,
  33816, 37890, 1056,
  38152, 2, 1104
]

def directEntry (k : Nat) : Int :=
  let s := k / 48
  let m := (k % 48) / 16
  let a := k % 16
  let b := if m = 2 then 4 * (a % 4) + a / 4 else a
  if (cyclicRows.getD (3*s+m) 0).testBit b then 1 else 0

def directTable : Array Int := (List.range 2256).toArray.map directEntry

theorem table_binding : directTable = at47Table := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.AT47Source
