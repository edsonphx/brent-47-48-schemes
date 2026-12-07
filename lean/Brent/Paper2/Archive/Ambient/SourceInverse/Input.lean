import Brent.Paper2.Archive.Ambient.Differential
import Brent.Paper2.Archive.Ambient.SourceInverse.Data0
import Brent.Paper2.Archive.Ambient.SourceInverse.Data1
import Brent.Paper2.Archive.Ambient.SourceInverse.Data2
import Brent.Paper2.Archive.Ambient.SourceInverse.Data3
import Brent.Paper2.Archive.Ambient.SourceInverse.Data4
import Brent.Paper2.Archive.Ambient.SourceInverse.Data5
import Brent.Paper2.Archive.Ambient.SourceInverse.Data6
import Brent.Paper2.Archive.Ambient.SourceInverse.Data7

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

private def sourceCols0 : Array Nat := #[27,40,79,95,126,137,150,151,152,154,155,157,158,159,166,167,168,170,171,172,173,174,183,184,185,186,187,188,190,191,221,238,271,287,315,321,366,383,390,391,392,394,395,397,398,399,406,407,408,410,411,412,413,414,423,424,425,426,427,428,430,431,462,479]
private def sourceCols1 : Array Nat := #[511,527,534,535,536,538,539,541,542,543,550,551,552,554,555,556,557,558,567,568,569,570,571,572,574,575,606,618,652,667,678,679,680,682,683,685,686,687,694,695,696,698,699,700,701,702,711,712,713,714,715,716,718,719,750,767,774,775,776,778,779,781,782,783]
private def sourceCols2 : Array Nat := #[790,791,792,794,795,796,797,798,807,808,809,810,811,812,814,815,843,859,870,871,872,874,875,877,878,879,886,887,888,890,891,892,893,894,903,904,905,906,907,908,910,911,935,955,991,1003,1014,1015,1016,1018,1019,1021,1022,1023,1030,1031,1032,1034,1035,1036,1037,1038,1047,1048]
private def sourceCols3 : Array Nat := #[1049,1050,1051,1052,1054,1055,1083,1090,1127,1146,1158,1159,1160,1162,1163,1165,1166,1167,1174,1175,1176,1178,1179,1180,1181,1182,1191,1192,1193,1194,1195,1196,1198,1199,1223,1243,1265,1295,1302,1303,1304,1306,1307,1309,1310,1311,1318,1319,1320,1322,1323,1324,1325,1326,1335,1336,1337,1338,1339,1340,1342,1343,1371,1385]
private def sourceCols4 : Array Nat := #[1416,1427,1459,1487,1494,1495,1496,1498,1499,1501,1502,1503,1510,1511,1512,1514,1515,1516,1517,1518,1527,1528,1529,1530,1531,1532,1534,1535,1565,1581,1590,1591,1592,1594,1595,1597,1598,1599,1606,1607,1608,1610,1611,1612,1613,1614,1623,1624,1625,1626,1627,1628,1630,1631,1638,1639,1640,1642,1643,1645,1646,1647,1654,1655]
private def sourceCols5 : Array Nat := #[1656,1658,1659,1660,1661,1662,1671,1672,1673,1674,1675,1676,1678,1679,1702,1723,1747,1775,1782,1783,1784,1786,1787,1789,1790,1791,1798,1799,1800,1802,1803,1804,1805,1806,1815,1816,1817,1818,1819,1820,1822,1823,1843,1868,1878,1879,1880,1882,1883,1885,1886,1887,1894,1895,1896,1898,1899,1900,1901,1902,1911,1912,1913,1914]
private def sourceCols6 : Array Nat := #[1915,1916,1918,1919,1946,1963,1977,1995,2003,2046,2060,2070,2071,2072,2074,2075,2077,2078,2079,2086,2087,2088,2090,2091,2092,2093,2094,2103,2104,2105,2106,2107,2108,2110,2111,2140,2152,2156,2159,2160,2162,2163,2170,2184,2188,2189,2190,2191,2195,2199,2203,2204,2207,2219,2221,2222,2223,2225,2229,2233,2236,2237,2238,2239]
private def sourceCols7 : Array Nat := #[2247,2251,2252,2253,2254,2255,2257,2258,2259,2260,2261,2262,2263,2264,2265,2266,2267,2269,2270,2271,2272,2273,2274,2275,2276,2277,2278,2279,2280,2281,2282,2283,2284,2285,2286,2287,2288,2289,2290,2291,2292,2293,2295,2296,2297,2298,2299,2300,2301,2302,2303]

private def sourceInverseColNat (j : Fin 499) : Nat :=
  match j.val / 64 with
  | 0 => sourceCols0.getD (j.val % 64) 0
  | 1 => sourceCols1.getD (j.val % 64) 0
  | 2 => sourceCols2.getD (j.val % 64) 0
  | 3 => sourceCols3.getD (j.val % 64) 0
  | 4 => sourceCols4.getD (j.val % 64) 0
  | 5 => sourceCols5.getD (j.val % 64) 0
  | 6 => sourceCols6.getD (j.val % 64) 0
  | 7 => sourceCols7.getD (j.val % 64) 0
  | _ => 0

def sourceInverseCol (j : Fin 499) : Fin 2304 := Fin.ofNat 2304 (sourceInverseColNat j)

private def sourceInverseRaw (j : Fin 499) : Row :=
  match j.val / 64 with
  | 0 => sourceInverseData0.getD (j.val % 64) zero
  | 1 => sourceInverseData1.getD (j.val % 64) zero
  | 2 => sourceInverseData2.getD (j.val % 64) zero
  | 3 => sourceInverseData3.getD (j.val % 64) zero
  | 4 => sourceInverseData4.getD (j.val % 64) zero
  | 5 => sourceInverseData5.getD (j.val % 64) zero
  | 6 => sourceInverseData6.getD (j.val % 64) zero
  | 7 => sourceInverseData7.getD (j.val % 64) zero
  | _ => zero

def sourceInverseWitness : RightInverse.Witness 499 499 499 := ⟨id,sourceInverseRaw⟩

def sourceMinorRow (i : Fin 499) : Brent.SparseRow.Row :=
  Brent.SparseRow.ofIndexed fun k : Fin 499 => (k.val,red (sourceEntry i (sourceInverseCol k)))

theorem sourceMinorRow_entry (i k : Fin 499) :
    Brent.SparseRow.coefficient k.val (sourceMinorRow i) = red (sourceEntry i (sourceInverseCol k)) := by
  rw [sourceMinorRow,Brent.SparseRow.coefficient_ofIndexed]
  simp [Fin.val_inj]

end Brent.Paper2.Archive.AmbientChart.Differential
