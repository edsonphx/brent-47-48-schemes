import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Data
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
open Brent.PackedRank Brent.Paper2.RankWitness
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def rowsAt (i : Nat) : Row :=
  let a := match i/256 with
    | 0 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.rows
    | _ => #[]
  a.getD (i%256) zero

def opsAt (i : Nat) : Nat × Nat :=
  let a := match i/256 with
    | 0 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerData.B0.ops
    | _ => #[]
  a.getD (i%256) (0,0)

def selected : Array (Fin 151) := #[12, 14, 41, 40, 8, 10, 4, 6, 33, 32, 0, 2, 146, 19, 143, 23, 18, 22, 17, 43, 21, 35, 16, 42, 20, 34, 28, 24, 3, 11, 29, 25, 1, 9, 39, 38, 37, 36, 44, 144, 139, 149, 27, 31, 26, 30, 13, 15, 5, 7, 45, 138, 142, 135, 136, 133, 137, 46, 134, 145, 140, 150, 131, 132, 129, 141, 147, 130, 127, 128, 125, 126, 123, 124, 121, 122, 119, 120, 117, 118, 115, 148, 116, 113, 114, 111, 112, 109, 110, 107, 108, 105, 106, 103, 104, 101, 102, 99, 100, 97, 98, 95, 96, 93, 94, 91, 92, 89, 90, 87, 88, 85, 86, 83, 84, 81, 82, 79, 80, 77, 78, 75, 76, 73, 74, 71, 72, 69, 70, 67, 68, 65, 66, 63, 64, 61, 62, 59, 60, 57, 58, 55, 56, 53, 54, 51, 52, 49, 50, 47, 48]
def pivots : Array (Fin 2304) := #[2303, 2302, 2301, 2300, 2299, 2298, 2295, 2294, 2293, 2292, 2291, 2290, 2289, 2287, 2286, 2285, 2283, 2281, 2279, 2278, 2277, 2276, 2275, 2274, 2273, 2272, 2271, 2270, 2269, 2268, 2263, 2262, 2261, 2260, 2255, 2254, 2253, 2252, 2247, 2246, 2245, 2244, 2239, 2237, 2235, 2233, 2207, 2206, 2199, 2198, 2183, 2182, 2178, 2159, 2142, 2111, 2110, 2107, 2095, 2092, 2087, 2078, 2063, 2047, 2015, 2014, 2013, 1999, 1967, 1951, 1919, 1903, 1871, 1855, 1823, 1807, 1775, 1759, 1727, 1708, 1679, 1678, 1654, 1623, 1615, 1574, 1564, 1535, 1515, 1487, 1464, 1439, 1423, 1387, 1370, 1338, 1324, 1295, 1279, 1246, 1231, 1198, 1178, 1150, 1125, 1094, 1079, 1047, 1038, 999, 981, 958, 934, 910, 895, 854, 839, 815, 799, 767, 751, 714, 702, 671, 654, 618, 603, 574, 552, 519, 510, 475, 459, 427, 415, 379, 363, 335, 315, 283, 269, 238, 223, 191, 167, 143, 121, 87, 71, 47, 28]
def coverage : Array (Option (Fin 151)) := #[some 10, some 32, some 11, some 28, some 6, some 48, some 7, some 49, some 4, some 33, some 5, some 29, some 0, some 46, some 1, some 47, some 22, some 18, some 16, some 13, some 24, some 20, some 17, some 15, some 27, some 31, some 44, some 42, some 26, some 30, some 45, some 43, some 9, some 8, some 25, some 21, some 37, some 36, some 35, some 34, some 3, some 2, some 23, some 19, some 38, some 50, some 57, some 149, some 150, some 147, some 148, some 145, some 146, some 143, some 144, some 141, some 142, some 139, some 140, some 137, some 138, some 135, some 136, some 133, some 134, some 131, some 132, some 129, some 130, some 127, some 128, some 125, some 126, some 123, some 124, some 121, some 122, some 119, some 120, some 117, some 118, some 115, some 116, some 113, some 114, some 111, some 112, some 109, some 110, some 107, some 108, some 105, some 106, some 103, some 104, some 101, some 102, some 99, some 100, some 97, some 98, some 95, some 96, some 93, some 94, some 91, some 92, some 89, some 90, some 87, some 88, some 85, some 86, some 83, some 84, some 80, some 82, some 78, some 79, some 76, some 77, some 74, some 75, some 72, some 73, some 70, some 71, some 68, some 69, some 64, some 67, some 62, some 63, some 55, some 58, some 53, some 54, some 56, some 51, some 40, some 60, some 65, some 52, some 14, some 39, some 59, some 12, some 66, some 81, some 41, some 61]

def trace : Trace 151 2304 151 where
  reduced i := rowsAt i.val
  operations i := let v := opsAt i.val; decodeOps v.1 v.2
  select i := selected.getD i.val 0
  pivot i := pivots.getD i.val 0
  cover i := coverage.getD i.val none

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerCert
