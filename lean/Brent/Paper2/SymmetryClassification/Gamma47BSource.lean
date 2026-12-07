import Brent.Paper2.Data.Gamma47B

/-! Original Gamma47-B bitmasks at pinned GitHub revision 5fd32f680acf2a7708ea6a2d40d10f7e7537957c.
SHA-256: 9433454d1178fe0314bf623b127fc9dd3f1a31ffb093cc64f5edc324437d858b.
The source uses cyclic factors. Transpose the third factor exactly once.
The independent replay rejects a direct interpretation (180 wrong ordered
coordinates and 96 failed Brent equations). -/
namespace Brent.Paper2.SymmetryClassification.Gamma47BSource

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def cyclicRows : Array Nat := #[
  11, 4113, 22796,
  13, 4353, 854,
  14, 4368, 12442,
  94, 5141, 43267,
  109, 6289, 22019,
  112, 49480, 3,
  158, 37144, 12291,
  173, 20801, 771,
  176, 7317, 42499,
  221, 22737, 1539,
  238, 37917, 40963,
  781, 4504, 12389,
  877, 34824, 29729,
  925, 39312, 12321,
  1291, 4882, 49301,
  1792, 43041, 5,
  2573, 12577, 85,
  2827, 39698, 49157,
  3083, 38929, 20485,
  3181, 37017, 21505,
  3218, 2184, 4097,
  3341, 12728, 101,
  3584, 5018, 49253,
  12302, 4421, 937,
  12382, 17472, 35617,
  12462, 21765, 801,
  24587, 4897, 3161,
  25867, 8226, 34001,
  27147, 13059, 1105,
  28672, 25618, 9,
  30583, 4095, 1,
  31717, 27629, 32769,
  36878, 12562, 153,
  38155, 13104, 32913,
  39428, 546, 17,
  45067, 22305, 3081,
  47062, 42974, 1025,
  48059, 61695, 33793,
  49163, 21521, 2313,
  49246, 20565, 35073,
  49313, 1092, 257,
  53248, 4965, 3241,
  56797, 65295, 1057,
  57008, 60522, 33825,
  57358, 12615, 169,
  60787, 52919, 33,
  61166, 65520, 32801
]

def directEntry (k : Nat) : Int :=
  let s := k / 48
  let m := (k % 48) / 16
  let a := k % 16
  let b := if m = 2 then 4 * (a % 4) + a / 4 else a
  if (cyclicRows.getD (3*s+m) 0).testBit b then 1 else 0

def directTable : Array Int := (List.range 2256).toArray.map directEntry

theorem table_binding : directTable = gamma47BTable := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.Gamma47BSource
