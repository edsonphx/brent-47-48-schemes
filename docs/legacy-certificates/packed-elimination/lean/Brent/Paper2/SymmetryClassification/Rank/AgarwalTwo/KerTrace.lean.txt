import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.Data
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.KerData.B0

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.KerCert
open Brent.PackedRank Brent.Paper2.RankWitness
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def rowsAt (i : Nat) : Row :=
  let a := match i/256 with
    | 0 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.KerData.B0.rows
    | _ => #[]
  a.getD (i%256) zero

def opsAt (i : Nat) : Nat × Nat :=
  let a := match i/256 with
    | 0 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.KerData.B0.ops
    | _ => #[]
  a.getD (i%256) (0,0)

def selected : Array (Fin 151) := #[12, 13, 33, 32, 8, 9, 37, 36, 4, 5, 0, 1, 144, 44, 40, 23, 31, 143, 22, 30, 45, 41, 21, 29, 20, 28, 3, 25, 7, 17, 2, 27, 6, 19, 14, 34, 35, 42, 10, 38, 139, 18, 46, 39, 148, 16, 24, 15, 140, 147, 150, 11, 43, 137, 138, 26, 146, 142, 149, 135, 136, 133, 134, 131, 132, 129, 130, 145, 127, 128, 125, 141, 126, 123, 124, 121, 122, 119, 120, 117, 118, 115, 116, 113, 114, 111, 112, 109, 110, 107, 108, 105, 106, 103, 104, 101, 102, 99, 100, 97, 98, 95, 96, 93, 94, 91, 92, 89, 90, 87, 88, 85, 86, 83, 84, 81, 82, 79, 80, 77, 78, 75, 76, 73, 74, 71, 72, 69, 70, 67, 68, 65, 66, 63, 64, 61, 62, 59, 60, 57, 58, 55, 56, 53, 54, 51, 52, 49, 50, 47, 48]
def pivots : Array (Fin 2304) := #[2303, 2302, 2301, 2300, 2299, 2298, 2297, 2296, 2295, 2294, 2291, 2290, 2289, 2287, 2286, 2285, 2284, 2283, 2281, 2280, 2279, 2278, 2277, 2276, 2273, 2272, 2271, 2270, 2269, 2268, 2267, 2266, 2265, 2264, 2255, 2254, 2253, 2252, 2251, 2247, 2243, 2234, 2231, 2230, 2229, 2226, 2222, 2220, 2212, 2208, 2207, 2203, 2199, 2191, 2188, 2187, 2175, 2173, 2151, 2150, 2140, 2111, 2091, 2063, 2040, 2015, 1999, 1998, 1963, 1946, 1919, 1918, 1895, 1866, 1852, 1823, 1807, 1774, 1759, 1726, 1706, 1679, 1663, 1630, 1615, 1582, 1557, 1535, 1519, 1478, 1463, 1431, 1422, 1383, 1365, 1343, 1327, 1294, 1270, 1246, 1231, 1199, 1183, 1142, 1127, 1103, 1087, 1055, 1039, 1007, 991, 954, 942, 911, 895, 863, 846, 815, 790, 762, 747, 718, 696, 663, 654, 619, 603, 575, 559, 523, 511, 475, 459, 431, 415, 383, 363, 331, 317, 286, 271, 239, 215, 191, 174, 143, 121, 87, 71, 47, 28]
def coverage : Array (Option (Fin 151)) := #[some 10, some 11, some 30, some 26, some 8, some 9, some 32, some 28, some 4, some 5, some 38, some 51, some 0, some 1, some 34, some 47, some 45, some 29, some 41, some 33, some 24, some 22, some 18, some 15, some 46, some 27, some 55, some 31, some 25, some 23, some 19, some 16, some 3, some 2, some 35, some 36, some 7, some 6, some 39, some 43, some 14, some 21, some 37, some 52, some 13, some 20, some 42, some 149, some 150, some 147, some 148, some 145, some 146, some 143, some 144, some 141, some 142, some 139, some 140, some 137, some 138, some 135, some 136, some 133, some 134, some 131, some 132, some 129, some 130, some 127, some 128, some 125, some 126, some 123, some 124, some 121, some 122, some 119, some 120, some 117, some 118, some 115, some 116, some 113, some 114, some 111, some 112, some 109, some 110, some 107, some 108, some 105, some 106, some 103, some 104, some 101, some 102, some 99, some 100, some 97, some 98, some 95, some 96, some 93, some 94, some 91, some 92, some 89, some 90, some 87, some 88, some 85, some 86, some 83, some 84, some 81, some 82, some 79, some 80, some 77, some 78, some 75, some 76, some 73, some 74, some 70, some 72, some 68, some 69, some 65, some 66, some 63, some 64, some 61, some 62, some 59, some 60, some 53, some 54, some 40, some 48, some 71, some 57, some 17, some 12, some 67, some 56, some 49, some 44, some 58, some 50]

def trace : Trace 151 2304 151 where
  reduced i := rowsAt i.val
  operations i := let v := opsAt i.val; decodeOps v.1 v.2
  select i := selected.getD i.val 0
  pivot i := pivots.getD i.val 0
  cover i := coverage.getD i.val none

end Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.KerCert
