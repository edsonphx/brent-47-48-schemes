import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.Data
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B0
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B1
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B2
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B3
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B4
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B5
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B6
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B7
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8

/-! Original selected rows; direct packed right inverse. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def selectedChunk0 : Array Nat := #[31, 175, 223, 284, 255, 282, 281, 280, 279, 278, 277, 276, 275, 274, 273, 272, 30, 159, 189, 188, 187, 186, 185, 184, 183, 182, 181, 180, 179, 178, 177, 176, 29, 173, 221, 332, 269, 330, 303, 328, 327, 326, 325, 324, 323, 322, 321, 320, 15, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32]
private def selectedChunk1 : Array Nat := #[27, 171, 219, 380, 267, 378, 315, 351, 375, 374, 373, 372, 371, 370, 369, 368, 26, 170, 218, 860, 266, 399, 314, 362, 447, 591, 506, 831, 746, 850, 849, 848, 25, 169, 111, 217, 265, 745, 313, 361, 505, 639, 841, 1033, 851, 1225, 1417, 1369, 24, 168, 216, 687, 264, 744, 312, 360, 504, 840, 853, 975, 936, 1032, 1407, 1080]
private def selectedChunk2 : Array Nat := #[23, 167, 207, 236, 235, 234, 233, 232, 63, 230, 229, 228, 227, 226, 225, 224, 22, 166, 214, 524, 262, 522, 310, 358, 231, 518, 517, 495, 515, 514, 513, 512, 21, 165, 213, 783, 261, 543, 309, 357, 501, 837, 741, 879, 947, 946, 945, 944, 20, 164, 212, 1076, 260, 740, 308, 356, 500, 836, 932, 1028, 1220, 1364, 1263, 1455]
private def selectedChunk3 : Array Nat := #[19, 163, 211, 764, 259, 735, 307, 355, 499, 758, 757, 516, 755, 754, 753, 752, 18, 162, 210, 956, 258, 738, 306, 354, 498, 834, 927, 948, 1043, 1042, 1041, 1040, 17, 161, 209, 1071, 257, 737, 305, 353, 497, 833, 929, 756, 852, 1081, 1089, 1088, 16, 160, 208, 1072, 256, 736, 304, 352, 496, 832, 928, 1024, 1090, 1224, 1408, 1216]
private def selectedChunk4 : Array Nat := #[127, 254, 283, 398, 319, 542, 494, 568, 567, 566, 565, 564, 563, 562, 561, 560, 126, 158, 190, 668, 318, 558, 569, 570, 606, 638, 661, 660, 659, 658, 657, 656, 125, 334, 329, 333, 302, 557, 335, 365, 509, 653, 701, 605, 749, 845, 1406, 1229, 14, 172, 124, 220, 268, 556, 316, 364, 508, 652, 700, 604, 748, 892, 1416, 1214]
private def selectedChunk5 : Array Nat := #[123, 350, 376, 555, 377, 590, 446, 616, 615, 614, 613, 612, 611, 610, 609, 608, 122, 554, 572, 620, 602, 617, 621, 662, 650, 734, 664, 854, 830, 698, 1418, 1227, 110, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 120, 552, 669, 686, 600, 618, 665, 666, 648, 710, 709, 708, 707, 706, 705, 704]
private def selectedChunk6 : Array Nat := #[119, 206, 237, 551, 311, 599, 839, 855, 62, 647, 695, 887, 935, 994, 993, 992, 118, 550, 520, 694, 521, 598, 782, 856, 646, 838, 857, 861, 862, 878, 897, 896, 117, 549, 573, 693, 571, 597, 843, 933, 645, 885, 898, 997, 981, 1092, 1262, 1217, 116, 548, 692, 884, 596, 1700, 1409, 1604, 644, 1124, 1454, 1742, 980, 1743, 1838, 115]
private def selectedChunk7 : Array Nat := #[547, 691, 760, 595, 761, 835, 904, 643, 883, 931, 1093, 974, 1027, 1411, 1219, 114, 546, 690, 882, 594, 926, 950, 952, 642, 949, 951, 957, 953, 1410, 1424, 2130, 113, 545, 689, 847, 593, 712, 858, 881, 641, 901, 996, 1025, 899, 939, 1412, 1425, 112, 544, 688, 880, 592, 1360, 2030, 1600, 640, 1120, 1984, 1696, 976, 2031, 2176, 285, 253]
private def selectedChunk8 : Array Nat := #[287, 428, 367, 397, 425, 424, 423, 422, 421, 420, 419, 418, 417, 416, 157, 222, 270, 798, 366, 414, 716, 906, 493, 637, 742, 829, 973, 1078, 1278, 1222, 413, 797, 893, 941, 301, 989, 1069, 1037, 1133, 1181, 1373, 1277, 1325, 1469, 1757, 1853, 13, 412, 796, 988, 1036, 940, 1213, 1240, 1084, 1132, 1180, 1236, 1235, 1234, 1233, 1232, 349, 381]
private def selectedChunk9 : Array Nat := #[382, 795, 411, 426, 977, 445, 510, 589, 1035, 1075, 733, 1091, 1137, 1094, 410, 430, 429, 794, 427, 541, 750, 978, 759, 763, 842, 955, 1218, 1074, 1274, 1466, 109, 409, 793, 1321, 937, 1095, 1753, 1801, 877, 1129, 1465, 1177, 1273, 1470, 1849, 408, 685, 792, 1320, 1136, 1128, 1272, 1368, 1176, 1405, 1428, 1429, 1427, 1432, 1464, 1760, 205, 238, 263]
private def selectedChunk10 : Array Nat := #[791, 502, 407, 979, 998, 61, 743, 1021, 1000, 1117, 1079, 1271, 1215, 406, 525, 526, 781, 811, 810, 809, 808, 807, 806, 805, 804, 803, 802, 801, 800, 405, 789, 813, 812, 925, 930, 943, 1048, 1077, 1096, 1118, 1097, 1221, 1241, 1261, 1280, 404, 788, 1268, 1292, 1291, 1290, 1289, 1288, 1172, 1286, 1285, 1284, 1283, 1282, 1281, 1460, 403, 765, 767]
private def selectedChunk11 : Array Nat := #[787, 958, 739, 1001, 1083, 1123, 1171, 1175, 1267, 1315, 1459, 1747, 1843, 402, 786, 959, 1119, 986, 934, 1026, 1029, 1082, 1170, 1362, 1266, 1458, 1472, 1473, 1602, 401, 785, 890, 1313, 1070, 1031, 1121, 1358, 1073, 1122, 1169, 1265, 1426, 1601, 1741, 1841, 400, 784, 1264, 1312, 1361, 1744, 1792, 2223, 1168, 1456, 1648, 1840, 396, 252, 540, 574, 463, 607, 1068]
private def selectedChunk12 : Array Nat := #[492, 79, 655, 876, 1004, 972, 1034, 1275, 1851, 156, 702, 909, 828, 462, 670, 905, 1098, 78, 636, 924, 1597, 900, 1404, 1702, 1854, 1100, 1565, 1901, 2045, 300, 1709, 461, 77, 1980, 2237, 12, 1212, 1243, 1276, 460, 1237, 1433, 1564, 76, 1244, 1308, 1310, 1762, 1740, 1790, 348, 478, 477, 476, 444, 474, 473, 472, 75, 470, 469, 468, 467, 466]
private def selectedChunk13 : Array Nat := #[465, 464, 479, 886, 1101, 1138, 458, 732, 1020, 74, 1596, 1371, 1800, 1692, 1850, 108, 553, 697, 889, 457, 588, 1705, 1897, 73, 903, 983, 2041, 622, 684, 717, 891, 456, 714, 713, 715, 72, 711, 938, 1022, 984, 1045, 1185, 1044, 95, 94, 93, 92, 91, 90, 89, 88, 60, 86, 85, 84, 83, 82, 81, 80, 204, 780, 982, 1005, 454]
private def selectedChunk14 : Array Nat := #[1023, 1006, 1002, 70, 1046, 1047, 1038, 1125, 1139, 1260, 1520, 1049, 1126, 1269, 1293, 453, 1363, 1316, 1508, 69, 1116, 1356, 1287, 1413, 1788, 1844, 1295, 1323, 1605, 1506, 452, 1701, 1839, 1652, 68, 1836, 1549, 1555, 1939, 1603, 451, 1606, 1848, 67, 1548, 1795, 2035, 1554, 1650, 1693, 1694, 450, 1698, 66, 1793, 1842, 1030, 699, 1050, 1053, 449, 1051, 1052, 1054]
private def selectedChunk15 : Array Nat := #[65, 1102, 1130, 1140, 1141, 1239, 1279, 1143, 1504, 1649, 1697, 1746, 448, 1794, 64, 2032, 395, 251, 539, 703, 491, 519, 1067, 971, 1173, 875, 902, 1184, 1211, 1329, 1377, 1242, 155, 827, 1135, 908, 859, 923, 1131, 1144, 635, 1145, 1147, 1149, 1151, 1330, 1552, 1186, 1245, 1517, 1661, 2012, 299, 1805, 2009, 2008, 1403, 1613, 2005, 2004, 1979, 2002, 2001, 2000]
private def selectedChunk16 : Array Nat := #[11, 1226, 1357, 1430, 844, 1328, 1434, 1438, 1307, 1238, 1436, 1437, 1372, 1612, 1665, 1453, 347, 1019, 1148, 1414, 379, 587, 1577, 443, 731, 1166, 1550, 1467, 1164, 1570, 1569, 1568, 1178, 1163, 1167, 1337, 1228, 1165, 1188, 1336, 1230, 1331, 1333, 1332, 1334, 1419, 1474, 1475, 107, 1513, 1608, 1309, 1657, 1477, 1571, 719, 683, 1512, 888, 1576, 1643, 1673, 1664, 1666]
private def selectedChunk17 : Array Nat := #[1670, 1669, 1668, 1667, 1708, 203, 1150, 1311, 1384, 359, 1223, 1415, 1561, 59, 1115, 1335, 503, 1317, 1567, 1756, 1856, 779, 1247, 1174, 1189, 1322, 1319, 1338, 1339, 1340, 1451, 1259, 1616, 1452, 1376, 1566, 1366, 1378, 1379, 1420, 1385, 1457, 1610, 1355, 1461, 1481, 1787, 1476, 1480, 1988, 1479, 1739, 1990, 2132, 1835, 2003, 1359, 1471, 1580, 1581, 1579, 1578, 1611, 1748]
private def selectedChunk18 : Array Nat := #[1499, 1468, 1562, 1572, 1672, 1837, 1752, 2224, 1483, 1482, 1485, 1644, 1507, 1691, 1754, 1761, 1573, 1985, 1808, 2219, 1509, 1547, 1653, 1763, 1656, 1758, 1802, 1380, 1575, 1989, 2181, 2233, 2133, 1553, 2027, 2128, 2075, 394, 250, 538, 970, 490, 874, 1066, 1003, 999, 1210, 1574, 1804, 995, 1617, 1738, 154, 826, 990, 1500, 1803, 922, 1505, 1806, 634, 1402, 2042, 1986]
private def selectedChunk19 : Array Nat := #[2131, 1978, 2006, 2013, 298, 2010, 1931, 10, 1306, 1674, 1888, 1675, 1834, 1642, 346, 987, 1995, 1018, 442, 586, 730, 1786, 2138, 1594, 1618, 1162, 1890, 1690, 1994, 1891, 106, 1595, 1932, 2046, 985, 1993, 1187, 682, 1992, 2084, 2026, 2184, 2090, 202, 1498, 1511, 2011, 58, 1114, 1450, 2126, 778, 1258, 1883, 1991, 1930, 1546, 1354, 1892, 1987, 2122, 2170, 1882, 2218]
private def selectedChunk20 : Array Nat := #[2129, 2177, 393, 249, 537, 969, 489, 873, 1065, 1341, 1209, 1514, 1516, 1737, 1767, 1765, 1769, 2037, 153, 825, 1326, 1857, 1768, 921, 1934, 633, 1401, 1886, 1977, 1764, 1981, 297, 9, 1305, 1770, 1745, 1342, 1833, 1859, 1796, 1641, 1858, 1861, 2236, 345, 1017, 1646, 1755, 441, 585, 1948, 729, 1619, 1785, 2079, 1593, 2239, 1521, 1161, 1620, 1658, 1689, 105, 2092]
private def selectedChunk21 : Array Nat := #[1771, 681, 1864, 2025, 201, 1324, 1484, 1486, 1487, 1501, 1598, 1625, 57, 1113, 1556, 1449, 1810, 2073, 2083, 777, 1257, 1318, 1497, 1609, 1599, 1614, 1621, 1510, 1462, 1750, 1624, 1645, 1789, 1846, 1583, 1545, 1626, 1628, 1627, 1707, 1749, 1798, 1353, 1622, 1629, 1894, 1929, 2007, 2034, 2093, 1773, 1797, 2077, 2080, 2240, 1809, 2121, 2241, 2169, 1811, 2217, 1314, 2244, 2242]
private def selectedChunk22 : Array Nat := #[2085, 392, 248, 536, 968, 488, 872, 1064, 1208, 1736, 1976, 152, 824, 2094, 920, 632, 1400, 296, 8, 1304, 1832, 1640, 344, 1016, 1816, 2235, 440, 584, 728, 1784, 1563, 1592, 1799, 1160, 1688, 104, 1898, 1560, 680, 1704, 1772, 2024, 2232, 200, 1496, 1559, 1943, 2072, 2227, 56, 1112, 1448, 2123, 776, 1256, 2249, 1813, 2171, 2250, 2248, 1928, 1982, 2245, 2238]
private def selectedChunk23 : Array Nat := #[1544, 1352, 2120, 2168, 1880, 2216, 2081, 1817, 1936, 2225, 2246, 391, 247, 535, 799, 487, 527, 967, 1063, 751, 1099, 1190, 1192, 1191, 1207, 1423, 1712, 151, 823, 871, 1086, 1193, 919, 1195, 1381, 631, 1382, 1374, 1388, 1399, 1522, 1528, 1845, 1085, 1179, 1197, 1196, 295, 1194, 1386, 1503, 1370, 1375, 1387, 1523, 1524, 1671, 1713, 1952, 7, 1303, 1647, 1439, 1677]
private def selectedChunk24 : Array Nat := #[1676, 1735, 1678, 1710, 1639, 1812, 1814, 1819, 1818, 1905, 1831, 343, 766, 907, 1198, 439, 583, 1389, 507, 1502, 1525, 1783, 1526, 727, 1529, 1711, 2047, 1015, 1159, 1515, 1532, 1530, 1518, 1531, 1714, 1687, 1716, 1695, 1715, 2185, 103, 1631, 1945, 1591, 1527, 1860, 1775, 679, 1815, 1863, 1867, 1865, 1885, 1881, 2029, 1896, 2036, 199, 1495, 1367, 1607, 1533, 1558, 1699]
private def selectedChunk25 : Array Nat := #[1651, 55, 1111, 1551, 1182, 1703, 1717, 1820, 2038, 775, 814, 1255, 1623, 1654, 1655, 1721, 1718, 1719, 1720, 1724, 2044, 1791, 2134, 1390, 1447, 1659, 1391, 1723, 1722, 1902, 1351, 1543, 1951, 1821, 1933, 1893, 1906, 2086, 1904, 2135, 1725, 1727, 1868, 1887, 1869, 1884, 1907, 1942, 1660, 1871, 1908, 2089, 1909, 2274, 2095, 1900, 1899, 1910, 1912, 2087, 2137, 2275, 2178, 1913]
private def selectedChunk26 : Array Nat := #[1916, 1889, 1903, 1944, 2023, 2124, 2215, 2180, 1879, 390, 246, 534, 966, 486, 870, 1062, 1206, 1734, 2182, 1914, 150, 671, 822, 1927, 910, 918, 630, 1398, 1974, 1983, 1949, 294, 1950, 6, 1302, 1917, 1830, 1638, 342, 623, 1534, 1014, 438, 582, 1937, 726, 1782, 1911, 1935, 1947, 1590, 894, 1158, 2142, 1686, 1996, 102, 1938, 1997, 2052, 601, 1953, 2056, 1954]
private def selectedChunk27 : Array Nat := #[649, 1957, 2048, 2053, 1955, 2028, 2049, 2057, 1956, 678, 2136, 2060, 1964, 2022, 2172, 1958, 2050, 198, 1494, 1960, 54, 1110, 1446, 2071, 774, 1254, 1926, 1542, 1350, 2118, 2166, 1878, 2214, 2179, 389, 245, 533, 965, 485, 869, 1061, 1205, 1733, 1855, 1766, 1973, 2143, 149, 821, 917, 629, 1397, 2088, 2141, 293, 5, 1301, 1870, 1829, 1637, 341, 1013, 437, 581]
private def selectedChunk28 : Array Nat := #[725, 1781, 1589, 1157, 1685, 101, 2021, 677, 197, 1493, 2054, 1751, 1966, 53, 1109, 1445, 2069, 773, 1253, 1925, 1975, 1541, 2014, 2033, 1961, 1349, 2119, 2082, 2117, 1877, 2165, 2213, 388, 244, 532, 964, 484, 868, 1060, 1204, 1732, 1972, 148, 820, 916, 628, 1396, 292, 4, 1300, 1828, 1636, 340, 1012, 2043, 436, 580, 724, 1780, 1588, 1156, 1684, 100, 2020]
private def selectedChunk29 : Array Nat := #[676, 2051, 2055, 196, 1492, 2039, 2068, 52, 1108, 1444, 2260, 772, 1252, 1924, 1940, 1540, 1348, 2058, 2116, 1876, 2164, 2062, 2061, 2059, 387, 243, 531, 963, 483, 867, 1059, 2200, 1203, 1731, 2183, 2196, 1971, 2194, 2193, 2192, 147, 819, 1662, 2074, 1435, 915, 1915, 1965, 627, 1134, 1395, 2100, 2078, 2076, 2097, 2096, 1967, 2070, 2098, 2156, 291, 1962, 2099, 2152]
private def selectedChunk30 : Array Nat := #[1421, 2127, 2104, 2148, 2108, 2146, 2145, 2144, 3, 1299, 1822, 2157, 2105, 1827, 2153, 2221, 2101, 1635, 2149, 2186, 2147, 2154, 2167, 2228, 339, 1011, 2158, 2201, 435, 579, 2262, 723, 1779, 2139, 2197, 1587, 2107, 1155, 2109, 1683, 2155, 2189, 2282, 1959, 2125, 2103, 99, 2019, 675, 2204, 2292, 2288, 2293, 195, 1491, 2205, 2206, 2067, 1146, 2202, 51, 1107, 1443, 2159]
private def selectedChunk31 : Array Nat := #[771, 1251, 2110, 2106, 1923, 2102, 2190, 2195, 1539, 1941, 2259, 1347, 2174, 2263, 2115, 2163, 1875, 2211, 386, 242, 530, 962, 482, 866, 1058, 1202, 1730, 1970, 146, 818, 667, 914, 626, 1394, 290, 2, 1298, 1826, 1634, 338, 1010, 434, 578, 722, 651, 1778, 1586, 1154, 1682, 98, 2261, 2018, 674, 194, 1490, 2066, 50, 1106, 1442, 2258, 770, 1250, 1922, 1538]
private def selectedChunk32 : Array Nat := #[1346, 2114, 2162, 1874, 2210, 385, 241, 529, 961, 481, 865, 1057, 1201, 1729, 1969, 145, 817, 913, 625, 1393, 289, 1, 1297, 1825, 1633, 1862, 337, 1009, 433, 577, 721, 1777, 1585, 1153, 1681, 97, 2017, 673, 193, 1489, 2065, 1847, 49, 1105, 1441, 2257, 769, 1249, 1921, 1537, 1345, 2113, 2161, 1873, 2209, 384, 240, 528, 960, 480, 864, 1056, 1200, 1728]
private def selectedChunk33 : Array Nat := #[1968, 144, 816, 912, 624, 1392, 288, 0, 1296, 1824, 1632, 336, 1008, 432, 576, 720, 471, 1776, 1584, 1152, 1680, 96, 2016, 672, 192, 1488, 455, 2064, 48, 1104, 1440, 2256, 768, 1248, 1920, 1536, 1344, 2112, 2160, 1872, 2198]

private def selectedAt (i : Fin 2153) : Fin 2304 :=
  let a := match i.val / 64 with
    | 0 => selectedChunk0
    | 1 => selectedChunk1
    | 2 => selectedChunk2
    | 3 => selectedChunk3
    | 4 => selectedChunk4
    | 5 => selectedChunk5
    | 6 => selectedChunk6
    | 7 => selectedChunk7
    | 8 => selectedChunk8
    | 9 => selectedChunk9
    | 10 => selectedChunk10
    | 11 => selectedChunk11
    | 12 => selectedChunk12
    | 13 => selectedChunk13
    | 14 => selectedChunk14
    | 15 => selectedChunk15
    | 16 => selectedChunk16
    | 17 => selectedChunk17
    | 18 => selectedChunk18
    | 19 => selectedChunk19
    | 20 => selectedChunk20
    | 21 => selectedChunk21
    | 22 => selectedChunk22
    | 23 => selectedChunk23
    | 24 => selectedChunk24
    | 25 => selectedChunk25
    | 26 => selectedChunk26
    | 27 => selectedChunk27
    | 28 => selectedChunk28
    | 29 => selectedChunk29
    | 30 => selectedChunk30
    | 31 => selectedChunk31
    | 32 => selectedChunk32
    | 33 => selectedChunk33
    | _ => #[]
  Fin.ofNat 2304 (a.getD (i.val % 64) 0)

private def raw (j : Fin 4096) : Row :=
  match j.val / 64 with
  | 0 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B0.inverseRows0.getD (j.val % 64) zero
  | 1 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B0.inverseRows1.getD (j.val % 64) zero
  | 2 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B0.inverseRows2.getD (j.val % 64) zero
  | 3 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B0.inverseRows3.getD (j.val % 64) zero
  | 4 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B0.inverseRows4.getD (j.val % 64) zero
  | 5 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B0.inverseRows5.getD (j.val % 64) zero
  | 6 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B0.inverseRows6.getD (j.val % 64) zero
  | 7 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B1.inverseRows7.getD (j.val % 64) zero
  | 8 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B1.inverseRows8.getD (j.val % 64) zero
  | 9 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B1.inverseRows9.getD (j.val % 64) zero
  | 10 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B1.inverseRows10.getD (j.val % 64) zero
  | 11 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B1.inverseRows11.getD (j.val % 64) zero
  | 12 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B1.inverseRows12.getD (j.val % 64) zero
  | 13 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B1.inverseRows13.getD (j.val % 64) zero
  | 14 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B2.inverseRows14.getD (j.val % 64) zero
  | 15 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B2.inverseRows15.getD (j.val % 64) zero
  | 16 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B2.inverseRows16.getD (j.val % 64) zero
  | 17 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B2.inverseRows17.getD (j.val % 64) zero
  | 18 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B2.inverseRows18.getD (j.val % 64) zero
  | 19 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B2.inverseRows19.getD (j.val % 64) zero
  | 20 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B2.inverseRows20.getD (j.val % 64) zero
  | 21 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B3.inverseRows21.getD (j.val % 64) zero
  | 22 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B3.inverseRows22.getD (j.val % 64) zero
  | 23 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B3.inverseRows23.getD (j.val % 64) zero
  | 24 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B3.inverseRows24.getD (j.val % 64) zero
  | 25 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B3.inverseRows25.getD (j.val % 64) zero
  | 26 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B3.inverseRows26.getD (j.val % 64) zero
  | 27 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B3.inverseRows27.getD (j.val % 64) zero
  | 28 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B4.inverseRows28.getD (j.val % 64) zero
  | 29 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B4.inverseRows29.getD (j.val % 64) zero
  | 30 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B4.inverseRows30.getD (j.val % 64) zero
  | 31 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B4.inverseRows31.getD (j.val % 64) zero
  | 32 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B4.inverseRows32.getD (j.val % 64) zero
  | 33 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B4.inverseRows33.getD (j.val % 64) zero
  | 34 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B4.inverseRows34.getD (j.val % 64) zero
  | 35 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B5.inverseRows35.getD (j.val % 64) zero
  | 36 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B5.inverseRows36.getD (j.val % 64) zero
  | 37 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B5.inverseRows37.getD (j.val % 64) zero
  | 38 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B5.inverseRows38.getD (j.val % 64) zero
  | 39 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B5.inverseRows39.getD (j.val % 64) zero
  | 40 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B5.inverseRows40.getD (j.val % 64) zero
  | 41 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B5.inverseRows41.getD (j.val % 64) zero
  | 42 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B6.inverseRows42.getD (j.val % 64) zero
  | 43 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B6.inverseRows43.getD (j.val % 64) zero
  | 44 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B6.inverseRows44.getD (j.val % 64) zero
  | 45 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B6.inverseRows45.getD (j.val % 64) zero
  | 46 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B6.inverseRows46.getD (j.val % 64) zero
  | 47 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B6.inverseRows47.getD (j.val % 64) zero
  | 48 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B6.inverseRows48.getD (j.val % 64) zero
  | 49 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B7.inverseRows49.getD (j.val % 64) zero
  | 50 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B7.inverseRows50.getD (j.val % 64) zero
  | 51 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B7.inverseRows51.getD (j.val % 64) zero
  | 52 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B7.inverseRows52.getD (j.val % 64) zero
  | 53 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B7.inverseRows53.getD (j.val % 64) zero
  | 54 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B7.inverseRows54.getD (j.val % 64) zero
  | 55 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B7.inverseRows55.getD (j.val % 64) zero
  | 56 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8.inverseRows56.getD (j.val % 64) zero
  | 57 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8.inverseRows57.getD (j.val % 64) zero
  | 58 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8.inverseRows58.getD (j.val % 64) zero
  | 59 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8.inverseRows59.getD (j.val % 64) zero
  | 60 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8.inverseRows60.getD (j.val % 64) zero
  | 61 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8.inverseRows61.getD (j.val % 64) zero
  | 62 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8.inverseRows62.getD (j.val % 64) zero
  | 63 => Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacData.B8.inverseRows63.getD (j.val % 64) zero
  | _ => zero

def witness : RightInverse.Witness 2304 4096 2153 := ⟨selectedAt,raw⟩

end Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.JacCert
