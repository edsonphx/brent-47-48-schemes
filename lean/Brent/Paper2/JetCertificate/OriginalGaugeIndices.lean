import Mathlib.Data.Fintype.Fin

/-! Small original gauge index set, independent of the coefficient archive.
The rank minor checks depend on this file, not on the 65 jet data blocks. -/
namespace Brent.Paper2.JetCertificate.OriginalGauge

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def freeNumbers : Array Nat := #[
  28, 47, 71, 87, 121, 142, 159, 174, 215, 239, 271, 286, 317, 331, 363, 383,
  397, 431, 444, 475, 511, 523, 535, 539, 542, 543, 575, 590, 618, 654, 662, 686,
  696, 747, 762, 781, 790, 846, 863, 866, 867, 870, 871, 874, 875, 877, 878, 879,
  893, 911, 942, 954, 991, 1006, 1023, 1055, 1071, 1103, 1127, 1142, 1153, 1155, 1157, 1159,
  1161, 1163, 1165, 1167, 1199, 1231, 1246, 1270, 1294, 1300, 1301, 1302, 1303, 1308, 1309, 1310,
  1311, 1343, 1365, 1383, 1422, 1431, 1463, 1478, 1503, 1531, 1535, 1557, 1582, 1599, 1615, 1633,
  1635, 1636, 1637, 1638, 1639, 1641, 1643, 1644, 1645, 1646, 1647, 1671, 1678, 1679, 1706, 1726,
  1741, 1774, 1791, 1807, 1852, 1866, 1885, 1895, 1945, 1946, 1963, 1999, 2015, 2040, 2063, 2078,
  2081, 2088, 2089, 2090, 2091, 2140, 2150, 2191, 2197, 2199, 2230, 2255, 2271, 2276, 2277, 2278,
  2279, 2280, 2283, 2284, 2285, 2286, 2287
]

def freeNumber (i : Fin 151) : Nat := freeNumbers.getD i.val 0

theorem freeNumber_lt (i : Fin 151) : freeNumber i < 2304 := by
  have h : ∀ j : Fin 151, freeNumber j < 2304 := by decide +kernel
  exact h i

def freeIndex (i : Fin 151) : Fin 2304 := ⟨freeNumber i, freeNumber_lt i⟩

end Brent.Paper2.JetCertificate.OriginalGauge
