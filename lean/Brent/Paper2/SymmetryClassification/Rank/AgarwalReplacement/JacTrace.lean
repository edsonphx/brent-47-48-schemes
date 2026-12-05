import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Data
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B0
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B1
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B2
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B3
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B4
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B5
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B6
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B7
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8

/-! Original selected rows; direct packed right inverse. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def selectedChunk0 : Array Nat := #[31, 175, 207, 236, 235, 234, 233, 232, 231, 230, 229, 228, 227, 226, 225, 224, 30, 174, 222, 668, 270, 606, 318, 639, 414, 495, 661, 660, 659, 658, 657, 656, 29, 173, 221, 284, 255, 282, 281, 280, 279, 278, 277, 276, 275, 274, 273, 272, 15, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32]
private def selectedChunk1 : Array Nat := #[27, 171, 219, 332, 267, 330, 303, 328, 327, 326, 325, 324, 323, 322, 321, 320, 26, 170, 218, 794, 266, 447, 314, 351, 410, 650, 662, 842, 602, 698, 897, 896, 25, 169, 111, 217, 265, 601, 313, 649, 409, 697, 735, 841, 793, 889, 1033, 985, 24, 168, 216, 543, 264, 600, 312, 648, 408, 696, 792, 840, 879, 888, 1023, 898]
private def selectedChunk2 : Array Nat := #[23, 159, 189, 188, 187, 186, 185, 184, 63, 182, 181, 180, 179, 178, 177, 176, 22, 166, 214, 428, 262, 426, 310, 424, 183, 422, 421, 399, 419, 418, 417, 416, 21, 165, 213, 716, 261, 597, 309, 645, 405, 687, 709, 708, 707, 706, 705, 704, 20, 164, 212, 788, 260, 596, 308, 644, 404, 692, 836, 927, 884, 980, 1071, 1172]
private def selectedChunk3 : Array Nat := #[19, 163, 211, 620, 259, 591, 307, 616, 403, 614, 613, 420, 611, 610, 609, 608, 18, 162, 210, 783, 258, 594, 306, 642, 402, 690, 805, 804, 803, 802, 801, 800, 17, 161, 209, 785, 257, 593, 305, 641, 401, 689, 833, 612, 881, 900, 993, 975, 16, 160, 208, 784, 256, 592, 304, 640, 400, 688, 832, 996, 880, 976, 1024, 992]
private def selectedChunk4 : Array Nat := #[127, 206, 237, 559, 271, 463, 398, 655, 511, 758, 757, 756, 703, 754, 753, 752, 126, 526, 525, 524, 462, 522, 521, 520, 494, 518, 517, 516, 515, 514, 513, 512, 125, 286, 285, 287, 254, 461, 317, 557, 413, 509, 653, 605, 701, 845, 1022, 893, 14, 172, 124, 220, 268, 460, 316, 556, 412, 508, 796, 604, 748, 1032, 1041, 878]
private def selectedChunk5 : Array Nat := #[123, 302, 333, 476, 329, 446, 350, 472, 471, 470, 469, 468, 467, 466, 465, 464, 122, 478, 477, 554, 458, 473, 590, 664, 506, 663, 638, 669, 686, 843, 1034, 891, 110, 142, 141, 140, 139, 138, 137, 136, 135, 134, 133, 132, 131, 130, 129, 128, 120, 542, 573, 572, 456, 474, 569, 568, 504, 566, 565, 564, 563, 562, 561, 560]
private def selectedChunk6 : Array Nat := #[119, 158, 190, 551, 263, 455, 647, 695, 62, 503, 764, 807, 734, 830, 849, 848, 118, 550, 429, 670, 425, 454, 646, 693, 502, 710, 665, 717, 711, 831, 926, 882, 117, 549, 651, 782, 453, 666, 699, 806, 501, 808, 812, 837, 741, 850, 1025, 885, 116, 548, 1026, 1940, 452, 1214, 1215, 1988, 500, 1070, 1124, 2132, 740, 1310, 1311, 115]
private def selectedChunk7 : Array Nat := #[547, 621, 718, 451, 617, 643, 691, 499, 787, 835, 979, 739, 852, 1027, 883, 114, 546, 786, 790, 450, 712, 713, 742, 498, 834, 853, 1028, 738, 1040, 1166, 1554, 113, 545, 791, 814, 449, 570, 810, 809, 497, 974, 977, 1029, 737, 1042, 1118, 1184, 112, 544, 1455, 1984, 448, 1168, 1454, 1936, 496, 978, 1408, 2128, 736, 1600, 1647, 239, 205]
private def selectedChunk8 : Array Nat := #[765, 733, 319, 598, 743, 761, 397, 760, 781, 847, 851, 860, 943, 877, 637, 795, 813, 886, 715, 685, 856, 746, 493, 838, 901, 942, 855, 899, 982, 986, 789, 941, 861, 989, 253, 749, 1181, 1853, 1021, 1085, 1133, 1517, 1277, 1229, 1325, 1949, 13, 890, 909, 908, 907, 700, 905, 904, 903, 844, 984, 940, 987, 991, 1044, 1045, 301, 334]
private def selectedChunk9 : Array Nat := #[862, 939, 349, 445, 857, 589, 615, 1046, 1035, 1052, 619, 1043, 1083, 1232, 911, 892, 1048, 938, 1049, 1053, 1084, 1086, 1087, 1082, 1165, 1122, 1167, 1170, 1174, 1185, 109, 937, 1050, 1273, 1187, 1177, 1225, 1849, 1129, 1081, 1188, 1705, 1189, 1192, 1321, 1176, 541, 936, 1054, 1193, 1132, 1195, 1213, 1128, 1080, 1130, 1228, 1235, 1234, 1224, 1309, 157, 215, 798]
private def selectedChunk10 : Array Nat := #[863, 406, 599, 762, 859, 61, 829, 983, 1031, 935, 1090, 1089, 1088, 719, 430, 925, 956, 955, 694, 953, 952, 951, 950, 949, 948, 947, 946, 945, 944, 959, 933, 995, 1005, 994, 954, 1000, 1004, 973, 997, 998, 1036, 1069, 1096, 1098, 1173, 1077, 932, 957, 1100, 1097, 1001, 1091, 1179, 1093, 1076, 1220, 1221, 1226, 1233, 1237, 1316, 623, 931, 1117]
private def selectedChunk11 : Array Nat := #[1363, 1099, 595, 1101, 1843, 1219, 1075, 1123, 1267, 1507, 1315, 1261, 2035, 1197, 930, 1126, 1236, 1227, 1218, 1890, 1243, 1095, 1074, 1266, 1092, 1240, 1314, 2034, 1317, 1103, 929, 1120, 1169, 1265, 1217, 1328, 1841, 1121, 1073, 1241, 1268, 1453, 1313, 1549, 1938, 1264, 928, 1696, 1360, 1744, 1216, 1888, 1840, 1357, 1072, 1937, 1312, 732, 204, 780, 766, 367, 876, 1134]
private def selectedChunk12 : Array Nat := #[396, 79, 1180, 1191, 1212, 1196, 1244, 1262, 1323, 636, 558, 1230, 1320, 366, 684, 1245, 1596, 78, 492, 1020, 1753, 1272, 1326, 1404, 1990, 1263, 1757, 1469, 1997, 252, 2189, 365, 77, 2125, 1661, 12, 1247, 1260, 1269, 364, 1276, 1281, 1752, 76, 1280, 1504, 1548, 1329, 1308, 1700, 300, 382, 381, 380, 348, 378, 377, 376, 75, 374, 373, 372, 371, 370]
private def selectedChunk13 : Array Nat := #[369, 368, 383, 1164, 1740, 1199, 362, 588, 1356, 74, 1742, 1941, 2124, 1322, 2220, 108, 553, 1945, 1993, 361, 444, 2185, 2221, 73, 1278, 1369, 1465, 575, 540, 1275, 1282, 360, 571, 1283, 1289, 72, 567, 1239, 1284, 744, 1285, 1290, 1288, 95, 94, 93, 92, 91, 90, 89, 88, 60, 86, 85, 84, 83, 82, 81, 80, 156, 924, 1006, 1030, 358]
private def selectedChunk14 : Array Nat := #[1002, 1145, 1144, 70, 828, 1119, 1140, 1139, 1138, 1137, 1136, 1151, 1116, 1149, 1148, 357, 1171, 1292, 1844, 69, 972, 1068, 1141, 1336, 1506, 1508, 1364, 1745, 1848, 1838, 356, 1748, 2133, 2228, 68, 1460, 1331, 1747, 2131, 1836, 355, 2083, 1932, 67, 1933, 1459, 1980, 1362, 1794, 1981, 2082, 354, 2226, 66, 1986, 1458, 1271, 555, 1274, 1291, 353, 1293, 1294, 1468]
private def selectedChunk15 : Array Nat := #[65, 1270, 1332, 1510, 1376, 1405, 1457, 1501, 1361, 1792, 2129, 1985, 352, 2224, 64, 1456, 423, 203, 779, 731, 395, 906, 875, 1135, 1143, 902, 1147, 1211, 1259, 1183, 1286, 1424, 635, 894, 1335, 1339, 667, 683, 1366, 1368, 491, 1019, 1287, 1359, 1373, 1367, 1375, 1377, 1378, 1406, 1437, 1436, 251, 1434, 1433, 1432, 1384, 1430, 1429, 1428, 1403, 1426, 1425, 1452]
private def selectedChunk16 : Array Nat := #[11, 1333, 1388, 1340, 652, 1307, 1337, 1411, 988, 1341, 1412, 1416, 1372, 1417, 1421, 1431, 299, 1131, 1390, 1389, 331, 443, 1358, 347, 587, 1371, 1380, 1381, 1385, 1409, 1420, 1808, 1379, 1163, 1422, 1418, 1355, 1186, 1407, 1419, 1427, 1435, 1466, 1471, 1438, 1503, 1617, 1616, 107, 1461, 1561, 1472, 2041, 1473, 1809, 1451, 539, 1509, 1499, 1513, 1516, 1568, 1550, 1552]
private def selectedChunk17 : Array Nat := #[1551, 1569, 1572, 1571, 1810, 155, 887, 1127, 1415, 311, 1474, 1470, 1505, 59, 827, 1477, 407, 1518, 1476, 1556, 1648, 1410, 923, 1414, 1553, 1480, 1520, 1482, 1562, 1067, 1555, 1573, 1904, 1547, 1643, 1905, 1003, 1115, 1413, 1484, 1521, 1146, 1558, 971, 1142, 1524, 1566, 1906, 1557, 1907, 1570, 1576, 1604, 1605, 1577, 1908, 1478, 1475, 1528, 1559, 1579, 1602, 1575, 1581]
private def selectedChunk18 : Array Nat := #[1525, 1595, 1565, 1601, 1597, 1606, 1707, 1657, 1598, 1514, 1603, 1608, 1618, 1624, 1625, 1741, 1626, 1619, 1743, 1913, 1583, 1529, 1629, 1580, 1612, 1620, 1691, 1694, 1739, 1939, 1912, 1942, 2230, 1761, 1856, 1760, 1762, 730, 202, 778, 874, 394, 763, 1210, 1258, 759, 1402, 1481, 1519, 755, 1594, 1660, 634, 1599, 750, 1628, 1650, 682, 1622, 1738, 490, 1018, 1697, 1786]
private def selectedChunk19 : Array Nat := #[1802, 1607, 1663, 1811, 250, 2045, 1768, 10, 1690, 1944, 1857, 1946, 1306, 1546, 298, 747, 1692, 1498, 346, 442, 586, 1630, 1765, 1699, 1698, 1162, 2032, 1354, 2234, 1909, 106, 1485, 1704, 1701, 745, 1756, 1450, 538, 1764, 2232, 1500, 1769, 1709, 154, 1511, 1834, 1835, 58, 826, 1066, 1816, 1642, 922, 1720, 1916, 1882, 1114, 970, 1812, 1917, 1931, 1930, 2026, 2170]
private def selectedChunk20 : Array Nat := #[1712, 1987, 729, 201, 777, 873, 393, 1242, 1209, 1772, 1257, 1401, 1737, 1763, 1593, 1773, 1858, 1813, 633, 1706, 1785, 1854, 1892, 681, 1860, 489, 1017, 2266, 1787, 1717, 1790, 249, 9, 1330, 1864, 1689, 1804, 1305, 1865, 1770, 1545, 1861, 1866, 1947, 297, 1497, 1884, 1868, 345, 441, 1886, 585, 1788, 1755, 1859, 2217, 2188, 1817, 1161, 1850, 1353, 2121, 105, 1948]
private def selectedChunk21 : Array Nat := #[1449, 537, 2033, 1992, 153, 1102, 1532, 1533, 1771, 1833, 1929, 2027, 57, 825, 1703, 1065, 1839, 2039, 2036, 1641, 921, 1710, 1749, 1867, 1222, 1869, 1837, 1702, 1078, 1862, 1716, 2038, 1318, 2025, 1462, 1113, 1645, 1676, 1386, 1674, 1673, 1672, 969, 1382, 1646, 1668, 1621, 1666, 1665, 1664, 1845, 1677, 2040, 2130, 1943, 1669, 1713, 2028, 1977, 2029, 2219, 1842, 2073, 2123]
private def selectedChunk22 : Array Nat := #[2037, 728, 200, 776, 872, 392, 1256, 1208, 1400, 1736, 1592, 632, 1658, 1784, 680, 488, 1016, 248, 8, 1688, 1304, 1544, 296, 1496, 2187, 1659, 344, 440, 584, 1791, 1789, 2216, 2120, 1160, 1352, 104, 1801, 1448, 536, 2184, 2043, 1656, 1800, 152, 1795, 1832, 1651, 1928, 2135, 56, 824, 1064, 1880, 1640, 920, 1796, 2077, 1662, 1989, 2236, 1671, 1670, 2024, 1667]
private def selectedChunk23 : Array Nat := #[1112, 968, 2072, 1976, 2122, 2218, 1649, 1693, 1721, 1793, 1881, 431, 199, 775, 727, 391, 607, 811, 1774, 1039, 1567, 871, 1735, 1255, 1711, 1207, 1818, 631, 1055, 1610, 1182, 1374, 679, 1783, 1631, 487, 1015, 990, 1613, 1644, 1724, 1883, 1751, 797, 1343, 1725, 1746, 247, 1722, 1798, 1754, 1399, 1695, 1799, 1750, 1591, 1714, 1805, 1758, 7, 1582, 1560, 1715, 1718]
private def selectedChunk24 : Array Nat := #[1303, 1803, 1819, 1609, 1543, 1814, 1820, 1723, 1821, 1887, 1896, 295, 622, 1851, 1898, 343, 439, 1914, 411, 1495, 1766, 1950, 1979, 583, 1767, 2000, 1991, 1391, 1159, 1915, 2001, 1351, 1194, 1982, 2192, 1885, 1190, 2173, 1918, 1611, 103, 2089, 1687, 1726, 1719, 1806, 1447, 535, 1983, 1846, 1996, 2002, 2008, 2044, 1852, 2004, 2048, 151, 1175, 1655, 1978, 1870, 1831, 1897]
private def selectedChunk25 : Array Nat := #[1847, 55, 823, 1863, 1063, 1879, 1889, 2006, 2049, 1639, 919, 1652, 1675, 1893, 1894, 2009, 1797, 1899, 1902, 2052, 2074, 1891, 2050, 1007, 1111, 1900, 1653, 1895, 1952, 2042, 967, 1927, 2056, 1934, 2003, 2080, 1935, 2134, 2057, 2136, 1901, 1910, 2010, 2172, 1953, 1956, 2143, 2030, 1911, 1998, 2053, 2171, 1960, 2174, 2191, 2011, 1961, 2031, 2175, 2012, 2058, 2225, 2200, 2054]
private def selectedChunk26 : Array Nat := #[2140, 2005, 1957, 2060, 2084, 2167, 2227, 2238, 2229, 726, 198, 774, 870, 390, 1254, 1206, 1398, 1734, 1975, 1590, 527, 1782, 630, 2023, 2059, 678, 486, 1014, 2071, 2193, 2093, 246, 2051, 6, 1686, 2280, 1302, 1542, 294, 479, 1964, 1486, 342, 438, 2139, 582, 1494, 2046, 1995, 2075, 2201, 1994, 1158, 2081, 1350, 2086, 102, 1502, 1966, 2090, 457, 1530, 1962, 2118]
private def selectedChunk27 : Array Nat := #[505, 1526, 1958, 2091, 1523, 1522, 1954, 2137, 1446, 534, 2186, 2168, 1512, 1531, 2176, 1527, 1534, 150, 1830, 1926, 54, 822, 1062, 1878, 1638, 918, 2022, 1110, 966, 2070, 1974, 2166, 2231, 2282, 725, 197, 773, 869, 389, 1253, 1205, 1327, 1238, 1397, 1733, 1589, 1815, 629, 1781, 677, 485, 1013, 1822, 2190, 245, 5, 1342, 1685, 1301, 1541, 293, 1493, 341, 437]
private def selectedChunk28 : Array Nat := #[581, 2117, 2213, 1157, 1349, 101, 1445, 533, 149, 1223, 2007, 1829, 1925, 53, 821, 1061, 1877, 1637, 917, 2021, 1959, 1109, 2085, 2126, 1955, 965, 2055, 2069, 1973, 2119, 2138, 2141, 724, 196, 772, 868, 388, 1252, 1204, 1396, 1732, 1588, 628, 1780, 676, 484, 1012, 244, 4, 1684, 1300, 1540, 292, 1492, 1467, 340, 436, 580, 2116, 2212, 1156, 1348, 100, 1444]
private def selectedChunk29 : Array Nat := #[532, 1483, 1479, 148, 1828, 1463, 1924, 52, 820, 1060, 1876, 1636, 916, 2020, 2165, 1108, 964, 2068, 1972, 2164, 2180, 1965, 2177, 1963, 723, 195, 771, 867, 387, 1251, 1203, 2104, 1395, 1731, 2061, 2100, 1587, 2098, 2097, 2096, 627, 1779, 2105, 2181, 1051, 675, 1627, 2094, 483, 846, 1011, 2195, 2099, 1614, 2169, 2202, 2062, 2127, 2157, 2156, 243, 2154, 2153, 2152]
private def selectedChunk30 : Array Nat := #[1037, 2150, 2149, 2148, 2147, 2146, 2145, 2144, 3, 1683, 2088, 2108, 2106, 1299, 1578, 2248, 2101, 1539, 2194, 2215, 2203, 2205, 2241, 2240, 291, 1491, 2076, 2223, 339, 435, 2267, 579, 2102, 1563, 2103, 2211, 2079, 1155, 2222, 1347, 2214, 2242, 2284, 1383, 2115, 2179, 99, 1443, 531, 2196, 2249, 2265, 2243, 147, 1827, 2109, 2158, 1923, 858, 2197, 51, 819, 1059, 1875]
private def selectedChunk31 : Array Nat := #[1635, 915, 2297, 2296, 2019, 2204, 2288, 2251, 1107, 1365, 2155, 963, 2151, 2264, 2067, 1971, 2163, 2259, 722, 194, 770, 866, 386, 1250, 1202, 1394, 1730, 1586, 626, 1778, 523, 674, 482, 1010, 242, 2, 1682, 1298, 1538, 290, 1490, 338, 434, 578, 507, 2114, 2210, 1154, 1346, 98, 2250, 1442, 530, 146, 1826, 1922, 50, 818, 1058, 1874, 1634, 914, 2018, 1106]
private def selectedChunk32 : Array Nat := #[962, 2066, 1970, 2162, 2258, 721, 193, 769, 865, 385, 1249, 1201, 1393, 1729, 1585, 625, 1777, 673, 481, 1009, 241, 1, 1681, 1297, 1334, 1537, 289, 1489, 337, 433, 577, 2113, 2209, 1153, 1345, 97, 1441, 529, 145, 1825, 1921, 1319, 49, 817, 1057, 1873, 1633, 913, 2017, 1105, 961, 2065, 1969, 2161, 2257, 720, 192, 768, 864, 384, 1248, 1200, 1392, 1728]
private def selectedChunk33 : Array Nat := #[1584, 624, 1776, 672, 480, 1008, 240, 0, 1680, 1296, 1536, 288, 1488, 336, 432, 576, 375, 2112, 2208, 1152, 1344, 96, 1440, 528, 144, 1824, 359, 1920, 48, 816, 1056, 1872, 1632, 912, 2016, 1104, 960, 2064, 1968, 2160, 2256]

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
  | 0 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B0.inverseRows0.getD (j.val % 64) zero
  | 1 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B0.inverseRows1.getD (j.val % 64) zero
  | 2 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B0.inverseRows2.getD (j.val % 64) zero
  | 3 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B0.inverseRows3.getD (j.val % 64) zero
  | 4 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B0.inverseRows4.getD (j.val % 64) zero
  | 5 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B0.inverseRows5.getD (j.val % 64) zero
  | 6 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B0.inverseRows6.getD (j.val % 64) zero
  | 7 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B1.inverseRows7.getD (j.val % 64) zero
  | 8 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B1.inverseRows8.getD (j.val % 64) zero
  | 9 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B1.inverseRows9.getD (j.val % 64) zero
  | 10 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B1.inverseRows10.getD (j.val % 64) zero
  | 11 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B1.inverseRows11.getD (j.val % 64) zero
  | 12 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B1.inverseRows12.getD (j.val % 64) zero
  | 13 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B1.inverseRows13.getD (j.val % 64) zero
  | 14 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B2.inverseRows14.getD (j.val % 64) zero
  | 15 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B2.inverseRows15.getD (j.val % 64) zero
  | 16 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B2.inverseRows16.getD (j.val % 64) zero
  | 17 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B2.inverseRows17.getD (j.val % 64) zero
  | 18 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B2.inverseRows18.getD (j.val % 64) zero
  | 19 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B2.inverseRows19.getD (j.val % 64) zero
  | 20 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B2.inverseRows20.getD (j.val % 64) zero
  | 21 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B3.inverseRows21.getD (j.val % 64) zero
  | 22 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B3.inverseRows22.getD (j.val % 64) zero
  | 23 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B3.inverseRows23.getD (j.val % 64) zero
  | 24 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B3.inverseRows24.getD (j.val % 64) zero
  | 25 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B3.inverseRows25.getD (j.val % 64) zero
  | 26 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B3.inverseRows26.getD (j.val % 64) zero
  | 27 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B3.inverseRows27.getD (j.val % 64) zero
  | 28 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B4.inverseRows28.getD (j.val % 64) zero
  | 29 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B4.inverseRows29.getD (j.val % 64) zero
  | 30 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B4.inverseRows30.getD (j.val % 64) zero
  | 31 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B4.inverseRows31.getD (j.val % 64) zero
  | 32 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B4.inverseRows32.getD (j.val % 64) zero
  | 33 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B4.inverseRows33.getD (j.val % 64) zero
  | 34 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B4.inverseRows34.getD (j.val % 64) zero
  | 35 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B5.inverseRows35.getD (j.val % 64) zero
  | 36 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B5.inverseRows36.getD (j.val % 64) zero
  | 37 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B5.inverseRows37.getD (j.val % 64) zero
  | 38 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B5.inverseRows38.getD (j.val % 64) zero
  | 39 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B5.inverseRows39.getD (j.val % 64) zero
  | 40 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B5.inverseRows40.getD (j.val % 64) zero
  | 41 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B5.inverseRows41.getD (j.val % 64) zero
  | 42 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B6.inverseRows42.getD (j.val % 64) zero
  | 43 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B6.inverseRows43.getD (j.val % 64) zero
  | 44 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B6.inverseRows44.getD (j.val % 64) zero
  | 45 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B6.inverseRows45.getD (j.val % 64) zero
  | 46 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B6.inverseRows46.getD (j.val % 64) zero
  | 47 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B6.inverseRows47.getD (j.val % 64) zero
  | 48 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B6.inverseRows48.getD (j.val % 64) zero
  | 49 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B7.inverseRows49.getD (j.val % 64) zero
  | 50 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B7.inverseRows50.getD (j.val % 64) zero
  | 51 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B7.inverseRows51.getD (j.val % 64) zero
  | 52 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B7.inverseRows52.getD (j.val % 64) zero
  | 53 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B7.inverseRows53.getD (j.val % 64) zero
  | 54 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B7.inverseRows54.getD (j.val % 64) zero
  | 55 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B7.inverseRows55.getD (j.val % 64) zero
  | 56 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8.inverseRows56.getD (j.val % 64) zero
  | 57 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8.inverseRows57.getD (j.val % 64) zero
  | 58 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8.inverseRows58.getD (j.val % 64) zero
  | 59 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8.inverseRows59.getD (j.val % 64) zero
  | 60 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8.inverseRows60.getD (j.val % 64) zero
  | 61 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8.inverseRows61.getD (j.val % 64) zero
  | 62 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8.inverseRows62.getD (j.val % 64) zero
  | 63 => Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacData.B8.inverseRows63.getD (j.val % 64) zero
  | _ => zero

def witness : RightInverse.Witness 2304 4096 2153 := ⟨selectedAt,raw⟩

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
