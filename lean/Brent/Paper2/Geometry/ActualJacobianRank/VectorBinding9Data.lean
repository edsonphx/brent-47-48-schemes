import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding9

def block0 : SparseRow.Row := [
  (0, Int.negSucc 1027), (1, 36), (2, Int.negSucc 2373), (3, 50), (4, 916), (5, Int.negSucc 1907), (6, Int.negSucc 4317), (7, Int.negSucc 1893),
  (8, 240), (9, 752), (10, 3162), (11, 738), (12, Int.negSucc 1899), (13, 908), (14, Int.negSucc 1501), (15, 922),
  (16, Int.negSucc 770), (20, Int.negSucc 14), (24, 226), (25, Int.negSucc 317), (26, 100), (29, Int.negSucc 317), (30, 100), (32, Int.negSucc 855),
  (33, 856), (35, Int.negSucc 855), (36, Int.negSucc 1571), (37, 1572), (39, Int.negSucc 1571), (40, Int.negSucc 429), (41, Int.negSucc 571), (42, 1686),
  (43, Int.negSucc 113), (44, 1002), (46, Int.negSucc 1685), (47, 686), (48, Int.negSucc 4557), (49, 486), (50, Int.negSucc 1055), (51, Int.negSucc 485),
  (52, 3986), (53, Int.negSucc 485), (54, 1056), (55, 486), (56, 2598), (57, Int.negSucc 485), (58, 1056), (59, 486),
  (60, Int.negSucc 4829), (61, 486), (62, Int.negSucc 1055), (63, Int.negSucc 485), (64, Int.negSucc 976), (65, Int.negSucc 1519), (66, Int.negSucc 142), (67, Int.negSucc 885),
  (68, 977), (69, 634), (70, 143), (73, Int.negSucc 635), (75, Int.negSucc 635), (77, Int.negSucc 931), (79, Int.negSucc 931), (81, 632),
  (82, Int.negSucc 1143), (83, 632), (84, 1144), (85, Int.negSucc 631), (86, 1144), (87, 512), (88, Int.negSucc 4115), (91, Int.negSucc 4115),
  (92, Int.negSucc 1371), (95, Int.negSucc 1371), (96, Int.negSucc 635), (98, 1958), (99, Int.negSucc 99), (100, 636), (102, Int.negSucc 2243), (103, 100),
  (104, 636), (106, Int.negSucc 3523), (107, 100), (108, 636), (110, Int.negSucc 3451), (111, 100), (112, Int.negSucc 84), (114, Int.negSucc 242),
  (115, 243), (117, 143), (120, Int.negSucc 84), (121, 1558), (122, Int.negSucc 242), (123, 243), (129, Int.negSucc 7031), (130, 7032),
  (132, 3344), (135, 3344), (137, Int.negSucc 2055), (138, 2056), (140, 3344), (141, 1600), (142, Int.negSucc 1599), (143, 3344),
  (144, Int.negSucc 1171), (145, 1964), (147, 520), (148, Int.negSucc 1171), (149, 1964), (150, 2344), (151, Int.negSucc 2623), (152, 1172),
  (153, 1964), (154, Int.negSucc 1959), (155, 3020), (156, 1172), (157, 1964), (158, Int.negSucc 3987), (159, 192), (160, Int.negSucc 242),
  (161, Int.negSucc 477), (162, Int.negSucc 234), (164, 135), (165, Int.negSucc 99), (166, Int.negSucc 234), (168, Int.negSucc 342), (169, 769), (170, 869)
]

def block1 : SparseRow.Row := [
  (171, Int.negSucc 370), (172, Int.negSucc 949), (173, Int.negSucc 591), (175, 128), (176, Int.negSucc 1471), (177, 408), (178, 670), (179, Int.negSucc 2377),
  (180, Int.negSucc 1471), (181, 1208), (182, 386), (183, Int.negSucc 2893), (186, 2466), (187, Int.negSucc 3037), (190, Int.negSucc 621), (191, 50),
  (192, 1044), (193, Int.negSucc 135), (194, 498), (195, 622), (196, Int.negSucc 471), (197, 708), (198, 74), (199, Int.negSucc 1193),
  (200, 3632), (201, 2452), (202, 3086), (203, Int.negSucc 1965), (204, 2344), (205, 1164), (206, 1798), (207, Int.negSucc 677),
  (208, 200), (209, Int.negSucc 1128), (210, Int.negSucc 527), (211, Int.negSucc 327), (213, Int.negSucc 1128), (214, Int.negSucc 327), (215, Int.negSucc 127), (216, 636),
  (218, Int.negSucc 635), (219, Int.negSucc 635), (220, Int.negSucc 931), (222, 932), (223, 932), (227, 170), (231, 286), (233, Int.negSucc 485),
  (234, 742), (237, Int.negSucc 485), (238, 742), (239, Int.negSucc 2115), (240, 842), (241, Int.negSucc 1521), (242, 1988), (243, 36),
  (244, Int.negSucc 269), (245, 2094), (246, Int.negSucc 2559), (247, 536), (248, 1118), (249, 3482), (250, Int.negSucc 3947), (251, 1924),
  (252, 1114), (253, Int.negSucc 1249), (254, 1716), (255, 308), (260, Int.negSucc 976), (261, Int.negSucc 776), (262, Int.negSucc 142), (263, Int.negSucc 142),
  (265, Int.negSucc 99), (267, Int.negSucc 99), (268, Int.negSucc 976), (269, Int.negSucc 633), (270, Int.negSucc 142), (276, 230), (279, Int.negSucc 1371), (280, Int.negSucc 2615),
  (281, 2616), (282, Int.negSucc 2615), (284, Int.negSucc 29), (285, Int.negSucc 199), (286, 200), (287, 1372), (289, 932), (291, Int.negSucc 425),
  (293, Int.negSucc 931), (295, 140), (297, Int.negSucc 931), (299, Int.negSucc 1139), (301, Int.negSucc 931), (303, Int.negSucc 1067), (305, 486), (308, Int.negSucc 84),
  (310, Int.negSucc 242), (311, 243), (313, 100), (316, 85), (317, 393), (318, 243), (319, Int.negSucc 242), (320, 2544),
  (321, Int.negSucc 3711), (322, Int.negSucc 3215), (323, 8784), (325, Int.negSucc 9375), (327, 9376), (328, Int.negSucc 2543), (330, 3216), (331, Int.negSucc 5071),
  (333, 4688), (335, Int.negSucc 4687), (336, Int.negSucc 799), (337, Int.negSucc 1979), (338, Int.negSucc 1345), (339, 2466), (340, 1372), (341, 2552),
  (342, 1918), (343, Int.negSucc 3037), (344, Int.negSucc 555), (345, Int.negSucc 1735), (346, Int.negSucc 1101), (347, 2222), (348, Int.negSucc 1443), (349, Int.negSucc 263)
]

def block2 : SparseRow.Row := [
  (350, Int.negSucc 897), (351, Int.negSucc 221), (352, Int.negSucc 1557), (355, 1400), (356, 143), (359, Int.negSucc 142), (363, Int.negSucc 157), (371, Int.negSucc 1757),
  (373, Int.negSucc 485), (374, 742), (379, Int.negSucc 513), (381, Int.negSucc 485), (382, 742), (383, 400), (385, 392), (386, 1988),
  (387, Int.negSucc 235), (389, Int.negSucc 391), (390, Int.negSucc 1987), (391, 236), (392, Int.negSucc 399), (394, Int.negSucc 3601), (395, Int.negSucc 3201), (396, Int.negSucc 399),
  (398, Int.negSucc 2885), (399, Int.negSucc 2485), (401, Int.negSucc 641), (403, 286), (405, Int.negSucc 1129), (407, Int.negSucc 285), (409, Int.negSucc 1241), (410, 30),
  (411, Int.negSucc 255), (412, Int.negSucc 369), (413, Int.negSucc 2063), (415, Int.negSucc 285), (417, 358), (418, Int.negSucc 2457), (419, 42), (420, 228),
  (421, Int.negSucc 585), (422, 2286), (423, 586), (424, 2288), (425, Int.negSucc 1443), (427, 2030), (428, 258), (429, 586),
  (430, Int.negSucc 657), (433, Int.negSucc 242), (434, 528), (435, 243), (436, 400), (437, Int.negSucc 242), (438, 528), (439, 243),
  (440, Int.negSucc 2221), (441, Int.negSucc 242), (442, 528), (443, 243), (444, 936), (445, 243), (446, Int.negSucc 527), (447, Int.negSucc 242),
  (448, 268), (449, 679), (450, 1097), (451, 911), (453, 343), (454, 343), (455, 343), (456, Int.negSucc 267),
  (457, Int.negSucc 1294), (458, Int.negSucc 1712), (459, Int.negSucc 1526), (465, Int.negSucc 1263), (466, 2288), (467, Int.negSucc 1263), (468, 2344), (471, 2344),
  (472, 7840), (473, Int.negSucc 1263), (474, 2288), (475, 6576), (476, 2344), (479, 2344), (480, Int.negSucc 473), (481, 706),
  (482, 72), (483, Int.negSucc 1191), (484, Int.negSucc 97), (485, Int.negSucc 1277), (486, Int.negSucc 643), (487, 1764), (488, Int.negSucc 1485), (489, Int.negSucc 2665),
  (490, Int.negSucc 2031), (491, 3152), (492, Int.negSucc 745), (493, 434), (494, Int.negSucc 199), (495, Int.negSucc 919), (497, 486), (499, 486),
  (500, Int.negSucc 976), (501, Int.negSucc 633), (502, Int.negSucc 142), (505, 100), (507, 100), (508, 977), (509, 1027), (510, 143),
  (511, 393), (513, 486), (514, Int.negSucc 741), (519, 2344), (521, Int.negSucc 485), (522, 742), (523, 928), (527, Int.negSucc 1171),
  (529, Int.negSucc 2477), (530, 686), (531, Int.negSucc 1691), (533, 2058), (534, Int.negSucc 3115), (535, 2258), (536, 1172), (537, Int.negSucc 3605)
]

def block3 : SparseRow.Row := [
  (538, Int.negSucc 485), (539, Int.negSucc 2819), (541, Int.negSucc 557), (542, Int.negSucc 3115), (543, Int.negSucc 357), (544, Int.negSucc 69), (547, 356), (548, Int.negSucc 129),
  (549, Int.negSucc 199), (550, 100), (552, 100), (553, 1202), (554, 1202), (555, Int.negSucc 385), (556, 270), (557, Int.negSucc 85),
  (558, Int.negSucc 185), (561, 616), (562, Int.negSucc 1543), (563, Int.negSucc 257), (564, 586), (567, 300), (568, 2160), (569, Int.negSucc 1543),
  (570, 158), (571, 200), (572, 586), (574, 300), (576, 636), (579, 100), (580, Int.negSucc 635), (582, 286),
  (583, Int.negSucc 99), (584, 636), (586, 1294), (587, 100), (588, 636), (590, 650), (591, 100), (592, Int.negSucc 1917),
  (593, 1129), (594, 2246), (595, 2046), (596, 343), (598, Int.negSucc 342), (599, Int.negSucc 342), (600, 1302), (601, Int.negSucc 1128),
  (602, Int.negSucc 1629), (603, Int.negSucc 1429), (608, Int.negSucc 3343), (611, Int.negSucc 3343), (613, Int.negSucc 2343), (614, 2344), (616, Int.negSucc 3343), (617, Int.negSucc 7839),
  (618, 7840), (619, Int.negSucc 3343), (621, Int.negSucc 2343), (622, 2344), (624, 1272), (626, Int.negSucc 1717), (627, 200), (628, 1272),
  (630, Int.negSucc 5033), (631, 200), (632, Int.negSucc 1271), (634, 3678), (635, Int.negSucc 199), (636, Int.negSucc 1271), (638, 6678), (639, Int.negSucc 199),
  (640, Int.negSucc 284), (642, 285), (644, Int.negSucc 184), (646, 185), (648, 1112), (649, Int.negSucc 348), (650, Int.negSucc 1575), (651, 371),
  (653, 349), (654, 464), (655, Int.negSucc 370), (656, 1672), (659, 1672), (660, 1672), (661, 1144), (662, Int.negSucc 1143),
  (663, 1672), (672, 1774), (675, 586), (676, Int.negSucc 469), (678, 1342), (679, Int.negSucc 99), (680, Int.negSucc 1279), (682, 1666),
  (683, Int.negSucc 585), (684, 838), (686, 2650), (687, Int.negSucc 99), (688, 393), (689, Int.negSucc 1074), (690, Int.negSucc 292), (691, 293),
  (692, 100), (697, Int.negSucc 267), (698, Int.negSucc 49), (699, Int.negSucc 49), (700, 243), (704, Int.negSucc 4787), (705, Int.negSucc 3275), (706, 1620),
  (707, Int.negSucc 5299), (708, 10188), (709, Int.negSucc 4827), (710, 4540), (711, 10356), (712, 2500), (713, Int.negSucc 3523), (714, 5180),
  (715, 3012), (716, 4356), (717, 3404), (718, Int.negSucc 2091), (719, 2924), (720, Int.negSucc 1431), (721, Int.negSucc 3795), (722, 4262)
]

def block4 : SparseRow.Row := [
  (723, Int.negSucc 2237), (724, 2004), (725, 4368), (726, Int.negSucc 4833), (727, 2810), (728, Int.negSucc 1187), (729, Int.negSucc 3551), (730, 4018),
  (731, Int.negSucc 1993), (732, Int.negSucc 811), (733, 1552), (734, Int.negSucc 2017), (735, Int.negSucc 5), (739, Int.negSucc 157), (740, 343), (743, Int.negSucc 342),
  (744, Int.negSucc 615), (747, 774), (753, 230), (754, Int.negSucc 229), (755, Int.negSucc 1371), (756, 586), (757, Int.negSucc 585), (758, 586),
  (760, 1960), (761, Int.negSucc 1729), (762, 1730), (763, Int.negSucc 1371), (764, 586), (765, Int.negSucc 585), (766, 586), (768, 3648),
  (769, 504), (770, 1156), (771, 216), (772, 1304), (773, 3648), (774, 1156), (775, 216), (776, Int.negSucc 2659),
  (777, Int.negSucc 623), (778, Int.negSucc 755), (779, Int.negSucc 755), (780, Int.negSucc 631), (781, 2204), (782, Int.negSucc 755), (783, Int.negSucc 755), (785, Int.negSucc 506),
  (786, Int.negSucc 263), (787, 371), (789, Int.negSucc 348), (790, Int.negSucc 706), (791, 128), (793, 586), (794, 586), (796, 982),
  (798, Int.negSucc 981), (800, 1512), (801, Int.negSucc 1171), (802, 4888), (803, Int.negSucc 3975), (804, 1744), (805, Int.negSucc 1171), (806, 5404),
  (807, Int.negSucc 4259), (808, 1684), (809, 340), (811, 2596), (812, Int.negSucc 4491), (813, 340), (814, Int.negSucc 3087), (815, Int.negSucc 491),
  (816, Int.negSucc 471), (817, Int.negSucc 519), (818, Int.negSucc 2929), (819, Int.negSucc 505), (820, 2844), (821, Int.negSucc 3835), (822, Int.negSucc 6245), (823, Int.negSucc 3821),
  (824, Int.negSucc 1487), (825, 2480), (826, 4890), (827, 2466), (828, Int.negSucc 4487), (829, 5480), (830, 7890), (831, 5466),
  (836, Int.negSucc 463), (837, Int.negSucc 348), (839, 371), (840, Int.negSucc 99), (842, 100), (844, Int.negSucc 320), (845, Int.negSucc 348), (846, Int.negSucc 142),
  (847, 371), (852, 1202), (853, Int.negSucc 199), (854, Int.negSucc 1685), (855, 886), (856, Int.negSucc 2615), (857, 2616), (859, Int.negSucc 2615),
  (860, Int.negSucc 1001), (862, 1686), (863, Int.negSucc 685), (866, 686), (867, 786), (868, 266), (869, Int.negSucc 685), (870, Int.negSucc 3381),
  (871, Int.negSucc 485), (873, 2160), (874, Int.negSucc 685), (875, 1374), (876, Int.negSucc 865), (877, 1930), (878, 3982), (879, 1730),
  (880, Int.negSucc 1854), (881, 2039), (882, 2611), (883, 1825), (884, Int.negSucc 4008), (885, Int.negSucc 2536), (886, 2425), (887, Int.negSucc 1182)
]

def block5 : SparseRow.Row := [
  (888, 1053), (889, Int.negSucc 1608), (890, Int.negSucc 1408), (891, Int.negSucc 1794), (892, Int.negSucc 3722), (893, Int.negSucc 2536), (894, 2139), (895, Int.negSucc 1182),
  (897, Int.negSucc 585), (898, Int.negSucc 1943), (899, 2230), (900, Int.negSucc 3673), (901, 3058), (903, Int.negSucc 1871), (904, 2616), (905, Int.negSucc 2029),
  (906, 3816), (907, Int.negSucc 1485), (908, 3674), (909, Int.negSucc 3057), (910, 586), (911, 1286), (912, Int.negSucc 2117), (913, 2310),
  (914, Int.negSucc 199), (915, Int.negSucc 2223), (916, 1198), (917, Int.negSucc 1005), (918, 3116), (919, 1092), (920, 158), (921, Int.negSucc 349),
  (922, Int.negSucc 1759), (923, 264), (924, Int.negSucc 2841), (925, 2650), (926, Int.negSucc 4759), (927, Int.negSucc 2735), (928, Int.negSucc 485), (930, 486),
  (932, Int.negSucc 392), (933, 349), (934, 857), (935, Int.negSucc 370), (936, Int.negSucc 99), (938, 100), (941, Int.negSucc 348), (942, Int.negSucc 463),
  (943, 371), (944, Int.negSucc 199), (945, 486), (946, Int.negSucc 927), (947, Int.negSucc 199), (950, Int.negSucc 2343), (952, 200), (953, Int.negSucc 485),
  (955, 200), (958, 1172), (960, 1272), (962, Int.negSucc 305), (963, 200), (964, Int.negSucc 1271), (966, 878), (967, Int.negSucc 199),
  (968, Int.negSucc 1271), (970, 2266), (971, Int.negSucc 199), (972, 1272), (974, Int.negSucc 33), (975, 200), (977, Int.negSucc 770), (979, Int.negSucc 770),
  (981, Int.negSucc 14), (983, Int.negSucc 14), (984, Int.negSucc 976), (985, Int.negSucc 407), (986, Int.negSucc 142), (987, 226), (988, Int.negSucc 976), (989, Int.negSucc 633),
  (990, Int.negSucc 142), (993, Int.negSucc 1711), (994, 1712), (997, Int.negSucc 3143), (998, 3144), (1000, Int.negSucc 1671), (1003, Int.negSucc 1671), (1004, 1672),
  (1005, 1144), (1006, Int.negSucc 1143), (1007, 1672), (1009, Int.negSucc 1757), (1010, Int.negSucc 1231), (1011, 2930), (1012, 2444), (1013, Int.negSucc 305),
  (1014, 2730), (1015, 20), (1016, Int.negSucc 1127), (1017, Int.negSucc 585), (1018, Int.negSucc 2359), (1019, 1758), (1020, Int.negSucc 171), (1021, Int.negSucc 305),
  (1022, 114), (1023, 20), (1024, Int.negSucc 965), (1025, Int.negSucc 63), (1026, Int.negSucc 63), (1027, 680), (1028, Int.negSucc 605), (1029, 536),
  (1030, 236), (1031, 736), (1032, 492), (1033, 1594), (1034, 1594), (1035, Int.negSucc 777), (1036, 270), (1037, Int.negSucc 85),
  (1038, Int.negSucc 185), (1040, Int.negSucc 585), (1042, 672), (1043, 800), (1044, 100), (1047, 1142), (1048, Int.negSucc 585), (1050, 1130)
]

def block6 : SparseRow.Row := [
  (1051, Int.negSucc 901), (1052, 100), (1054, Int.negSucc 299), (1055, 842), (1057, Int.negSucc 931), (1059, Int.negSucc 649), (1061, 932), (1063, 936),
  (1065, Int.negSucc 931), (1067, 644), (1069, Int.negSucc 931), (1076, 434), (1077, Int.negSucc 1128), (1078, Int.negSucc 761), (1079, Int.negSucc 561), (1080, 100),
  (1082, Int.negSucc 99), (1083, Int.negSucc 99), (1084, 291), (1085, Int.negSucc 1128), (1086, Int.negSucc 618), (1087, Int.negSucc 418), (1092, 2544), (1094, Int.negSucc 3215),
  (1095, 5072), (1097, Int.negSucc 10463), (1099, 10464), (1100, Int.negSucc 2543), (1101, 800), (1102, 3216), (1103, Int.negSucc 5871), (1104, Int.negSucc 213),
  (1105, 22), (1106, Int.negSucc 2131), (1107, Int.negSucc 107), (1108, 786), (1109, Int.negSucc 593), (1110, 2704), (1111, 680), (1112, 2374),
  (1113, Int.negSucc 2565), (1114, 456), (1115, 2480), (1116, 1086), (1117, Int.negSucc 1277), (1118, Int.negSucc 831), (1119, 1192), (1120, 328),
  (1121, 1129), (1123, Int.negSucc 199), (1124, Int.negSucc 1213), (1125, Int.negSucc 1128), (1126, 886), (1127, 1086), (1128, Int.negSucc 635), (1130, 636),
  (1131, 636), (1132, Int.negSucc 931), (1134, 932), (1135, 932), (1136, 200), (1137, Int.negSucc 485), (1138, 572), (1139, 200),
  (1140, Int.negSucc 199), (1141, 486), (1143, Int.negSucc 199), (1146, Int.negSucc 2057), (1150, Int.negSucc 685), (1153, Int.negSucc 1771), (1154, 70), (1155, 1702),
  (1157, 1772), (1158, Int.negSucc 69), (1159, Int.negSucc 1701), (1160, 1788), (1161, 2180), (1162, Int.negSucc 1959), (1163, 1508), (1164, 1072),
  (1165, 1464), (1166, Int.negSucc 1959), (1167, 1508), (1169, 330), (1171, 286), (1173, 730), (1175, 286), (1176, Int.negSucc 1171),
  (1177, Int.negSucc 69), (1178, 1202), (1179, 916), (1180, 656), (1181, 1778), (1182, Int.negSucc 285), (1184, 100), (1185, 228),
  (1186, Int.negSucc 255), (1187, Int.negSucc 57), (1188, Int.negSucc 327), (1190, 28), (1191, 286), (1192, Int.negSucc 2387), (1193, 2030), (1194, Int.negSucc 2101),
  (1195, 1058), (1196, Int.negSucc 357), (1198, 328), (1200, 3008), (1201, Int.negSucc 3199), (1202, 1090), (1203, 3114), (1204, 3808),
  (1205, Int.negSucc 3999), (1206, 1890), (1207, 3914), (1208, Int.negSucc 1435), (1209, 1244), (1210, Int.negSucc 3353), (1211, Int.negSucc 1329), (1212, Int.negSucc 1135),
  (1213, 1328), (1214, 782), (1215, Int.negSucc 1241), (1217, Int.negSucc 770), (1218, Int.negSucc 770), (1219, Int.negSucc 770), (1221, Int.negSucc 14), (1222, Int.negSucc 14)
]

def block7 : SparseRow.Row := [
  (1223, Int.negSucc 14), (1224, 268), (1225, Int.negSucc 5), (1226, 412), (1227, 226), (1228, 268), (1229, Int.negSucc 231), (1230, 186),
  (1234, 856), (1238, 1572), (1240, Int.negSucc 199), (1241, 486), (1242, Int.negSucc 571), (1243, Int.negSucc 199), (1244, 200), (1245, Int.negSucc 485),
  (1247, 200), (1248, Int.negSucc 485), (1249, 2360), (1250, 200), (1251, Int.negSucc 169), (1252, Int.negSucc 485), (1253, 4532), (1254, 200),
  (1255, Int.negSucc 169), (1256, Int.negSucc 485), (1257, 260), (1258, 200), (1259, Int.negSucc 169), (1260, Int.negSucc 485), (1261, 2116), (1262, 200),
  (1263, Int.negSucc 169), (1267, Int.negSucc 127), (1269, 200), (1270, 200), (1271, Int.negSucc 127), (1273, Int.negSucc 635), (1274, Int.negSucc 635), (1277, 932),
  (1278, 932), (1280, 340), (1282, 340), (1284, 572), (1286, 572), (1289, 1312), (1290, Int.negSucc 1855), (1291, 3168),
  (1292, Int.negSucc 4231), (1293, 1312), (1294, Int.negSucc 6087), (1295, 3168), (1296, 600), (1297, Int.negSucc 991), (1298, Int.negSucc 2359), (1299, Int.negSucc 135),
  (1300, 1972), (1301, Int.negSucc 2363), (1302, Int.negSucc 2359), (1303, Int.negSucc 135), (1304, Int.negSucc 2315), (1305, 2716), (1306, Int.negSucc 485), (1307, Int.negSucc 885),
  (1308, Int.negSucc 371), (1309, Int.negSucc 27), (1310, 30), (1311, 430), (1312, Int.negSucc 1371), (1313, 400), (1314, 686), (1315, Int.negSucc 199),
  (1318, Int.negSucc 685), (1319, 200), (1320, 422), (1321, Int.negSucc 805), (1322, 30), (1323, Int.negSucc 255), (1325, Int.negSucc 835), (1327, Int.negSucc 285),
  (1328, 486), (1329, 358), (1330, Int.negSucc 599), (1331, 228), (1332, 844), (1334, Int.negSucc 957), (1335, 586), (1336, 358),
  (1338, Int.negSucc 2985), (1339, 400), (1340, Int.negSucc 357), (1342, 2586), (1344, 732), (1345, 260), (1346, 2670), (1347, 246),
  (1348, Int.negSucc 159), (1349, Int.negSucc 831), (1350, Int.negSucc 3241), (1351, Int.negSucc 817), (1352, 2400), (1353, Int.negSucc 3391), (1354, Int.negSucc 5801), (1355, Int.negSucc 3377),
  (1356, 2256), (1357, Int.negSucc 3247), (1358, Int.negSucc 5657), (1359, Int.negSucc 3233), (1360, 85), (1362, 243), (1363, Int.negSucc 242), (1364, Int.negSucc 84),
  (1365, 886), (1366, Int.negSucc 242), (1367, 243), (1369, 636), (1373, 932), (1377, 1002), (1378, Int.negSucc 1685), (1379, Int.negSucc 315),
  (1380, Int.negSucc 571), (1381, Int.negSucc 429), (1382, 1686), (1383, Int.negSucc 255), (1384, 2058), (1385, Int.negSucc 2057), (1387, 2058), (1388, 686)
]

def block8 : SparseRow.Row := [
  (1389, Int.negSucc 685), (1391, 686), (1393, Int.negSucc 1863), (1395, Int.negSucc 251), (1397, Int.negSucc 1863), (1399, 1920), (1401, Int.negSucc 1863), (1403, Int.negSucc 2351),
  (1405, Int.negSucc 1863), (1407, Int.negSucc 495), (1409, 285), (1410, 285), (1413, 185), (1414, 185), (1417, Int.negSucc 1111), (1418, Int.negSucc 1111),
  (1419, 128), (1423, Int.negSucc 127), (1424, 1272), (1425, Int.negSucc 1143), (1426, Int.negSucc 1607), (1427, 3680), (1428, 1272), (1430, Int.negSucc 1607),
  (1431, 2536), (1440, Int.negSucc 485), (1441, Int.negSucc 243), (1442, 200), (1443, Int.negSucc 169), (1444, 486), (1445, 816), (1446, Int.negSucc 199),
  (1447, 170), (1448, Int.negSucc 485), (1450, 200), (1451, Int.negSucc 169), (1452, 486), (1453, Int.negSucc 1999), (1454, Int.negSucc 199), (1455, 170),
  (1456, Int.negSucc 557), (1459, 400), (1460, Int.negSucc 327), (1463, 486), (1464, Int.negSucc 635), (1467, 636), (1468, Int.negSucc 931), (1471, 932),
  (1473, Int.negSucc 1311), (1474, 1856), (1475, Int.negSucc 3167), (1476, 1144), (1477, 1312), (1478, Int.negSucc 711), (1479, 3168), (1480, Int.negSucc 4115),
  (1482, Int.negSucc 4115), (1484, Int.negSucc 1371), (1486, Int.negSucc 1371), (1488, 1972), (1489, Int.negSucc 1757), (1490, 740), (1491, 2930), (1492, Int.negSucc 299),
  (1493, 466), (1494, Int.negSucc 13), (1495, Int.negSucc 751), (1496, 188), (1497, 1758), (1498, 1420), (1499, Int.negSucc 2929), (1500, 1544),
  (1501, Int.negSucc 1065), (1502, 1258), (1503, 1352), (1504, Int.negSucc 735), (1505, 1892), (1506, 1492), (1507, 1678), (1508, Int.negSucc 2489),
  (1509, Int.negSucc 617), (1510, 906), (1511, 736), (1512, 522), (1513, 34), (1514, Int.negSucc 165), (1515, 220), (1516, 2540),
  (1517, 1354), (1518, Int.negSucc 955), (1520, 100), (1522, Int.negSucc 1199), (1523, 528), (1524, Int.negSucc 585), (1526, 1472), (1527, 586),
  (1528, Int.negSucc 99), (1530, 456), (1531, 1344), (1532, 586), (1534, Int.negSucc 885), (1536, 3448), (1537, 1084), (1538, Int.negSucc 617),
  (1539, 2642), (1540, Int.negSucc 2875), (1541, Int.negSucc 511), (1542, 46), (1543, Int.negSucc 2069), (1544, Int.negSucc 315), (1545, 2048), (1546, Int.negSucc 2513),
  (1547, 490), (1548, Int.negSucc 459), (1549, 1904), (1550, Int.negSucc 2369), (1551, 346), (1552, Int.negSucc 84), (1553, Int.negSucc 199), (1554, Int.negSucc 242),
  (1555, 243), (1556, Int.negSucc 84), (1558, Int.negSucc 242), (1559, 243), (1561, Int.negSucc 635), (1565, 932), (1568, 170), (1569, Int.negSucc 169)
]

def block9 : SparseRow.Row := [
  (1570, 170), (1572, 286), (1573, Int.negSucc 285), (1574, 286), (1577, 230), (1578, Int.negSucc 229), (1579, Int.negSucc 1371), (1580, Int.negSucc 2115),
  (1581, 2346), (1582, Int.negSucc 2345), (1583, Int.negSucc 1371), (1584, Int.negSucc 1171), (1585, 1964), (1586, Int.negSucc 519), (1588, 1172), (1589, Int.negSucc 1963),
  (1590, 920), (1591, 400), (1592, 1172), (1593, 1964), (1594, Int.negSucc 1439), (1595, 156), (1596, Int.negSucc 1171), (1597, Int.negSucc 1963),
  (1598, Int.negSucc 1763), (1599, 2816), (1600, 478), (1601, Int.negSucc 242), (1603, Int.negSucc 720), (1604, 100), (1605, 135), (1607, 35),
  (1609, Int.negSucc 342), (1610, Int.negSucc 242), (1611, Int.negSucc 427), (1612, Int.negSucc 733), (1613, Int.negSucc 944), (1614, 100), (1615, Int.negSucc 310), (1617, Int.negSucc 1711),
  (1618, 620), (1619, 520), (1621, Int.negSucc 3143), (1622, 2208), (1623, 1508), (1624, Int.negSucc 1471), (1625, Int.negSucc 763), (1626, 3144),
  (1627, Int.negSucc 3679), (1628, 1472), (1629, Int.negSucc 35), (1631, 1336), (1633, Int.negSucc 1771), (1634, 670), (1635, 1102), (1637, Int.negSucc 1771),
  (1638, 2042), (1639, Int.negSucc 269), (1640, Int.negSucc 2299), (1641, Int.negSucc 1907), (1642, Int.negSucc 4303), (1643, 3852), (1644, 1844), (1645, 1452),
  (1646, 1616), (1647, Int.negSucc 1163), (1650, Int.negSucc 285), (1651, 600), (1653, 400), (1654, Int.negSucc 285), (1655, 600), (1656, Int.negSucc 1993),
  (1657, Int.negSucc 765), (1658, Int.negSucc 1601), (1659, Int.negSucc 1315), (1660, 686), (1661, Int.negSucc 149), (1662, 686), (1663, 400), (1665, Int.negSucc 357),
  (1666, 286), (1667, Int.negSucc 127), (1668, Int.negSucc 357), (1670, 328), (1671, Int.negSucc 885), (1672, 328), (1674, Int.negSucc 27), (1676, Int.negSucc 327),
  (1678, 28), (1680, Int.negSucc 969), (1681, 778), (1682, Int.negSucc 2887), (1683, Int.negSucc 863), (1684, 1202), (1685, Int.negSucc 1393), (1686, Int.negSucc 715),
  (1687, 1308), (1688, Int.negSucc 3069), (1689, 2878), (1690, Int.negSucc 4987), (1691, Int.negSucc 2963), (1692, Int.negSucc 1213), (1693, 1022), (1694, Int.negSucc 3131),
  (1695, Int.negSucc 1107), (1699, Int.negSucc 127), (1701, 143), (1702, 143), (1705, 1558), (1706, 1558), (1707, Int.negSucc 127), (1714, Int.negSucc 1757),
  (1716, Int.negSucc 199), (1717, 486), (1719, Int.negSucc 199), (1722, Int.negSucc 513), (1724, Int.negSucc 199), (1725, 486), (1726, 400), (1727, Int.negSucc 199),
  (1728, Int.negSucc 242), (1729, 2222), (1730, 100), (1731, Int.negSucc 84), (1732, Int.negSucc 242), (1733, 2622), (1734, 100), (1735, Int.negSucc 84)
]

def block10 : SparseRow.Row := [
  (1736, Int.negSucc 242), (1738, 100), (1739, Int.negSucc 84), (1740, 243), (1741, Int.negSucc 1285), (1742, Int.negSucc 99), (1743, 85), (1748, 268),
  (1749, Int.negSucc 2606), (1750, Int.negSucc 2188), (1751, Int.negSucc 2374), (1753, Int.negSucc 99), (1754, Int.negSucc 99), (1755, Int.negSucc 99), (1756, 268), (1757, Int.negSucc 2463),
  (1758, Int.negSucc 2045), (1759, Int.negSucc 2231), (1764, 800), (1765, 2624), (1766, Int.negSucc 2911), (1767, 6336), (1768, Int.negSucc 10463), (1770, Int.negSucc 10463),
  (1773, Int.negSucc 2623), (1774, 3712), (1775, Int.negSucc 6335), (1777, 2322), (1778, 343), (1779, 2115), (1781, 4586), (1782, Int.negSucc 142),
  (1783, Int.negSucc 1998), (1786, 343), (1787, 3309), (1789, Int.negSucc 3149), (1790, 143), (1791, 2835), (1793, Int.negSucc 242), (1794, Int.negSucc 242),
  (1795, Int.negSucc 242), (1796, Int.negSucc 42), (1797, Int.negSucc 993), (1798, Int.negSucc 199), (1799, 100), (1801, Int.negSucc 342), (1802, Int.negSucc 342), (1803, Int.negSucc 342),
  (1804, Int.negSucc 713), (1805, Int.negSucc 1163), (1806, 286), (1808, Int.negSucc 13243), (1809, 14276), (1810, Int.negSucc 13363), (1811, Int.negSucc 13475), (1812, 12756),
  (1813, 11364), (1814, 16692), (1815, Int.negSucc 17579), (1816, Int.negSucc 3691), (1817, 15188), (1818, Int.negSucc 3811), (1819, Int.negSucc 14387), (1820, Int.negSucc 10411),
  (1821, Int.negSucc 13707), (1822, Int.negSucc 15947), (1823, 21524), (1824, Int.negSucc 242), (1825, 73), (1826, 100), (1827, Int.negSucc 84), (1828, Int.negSucc 242),
  (1829, Int.negSucc 898), (1830, 100), (1831, Int.negSucc 84), (1832, 243), (1833, 321), (1834, Int.negSucc 99), (1835, 85), (1836, Int.negSucc 242),
  (1837, 509), (1838, 100), (1839, Int.negSucc 84), (1840, Int.negSucc 485), (1845, 318), (1846, Int.negSucc 99), (1848, Int.negSucc 99), (1852, Int.negSucc 392),
  (1853, Int.negSucc 317), (1854, 100), (1857, Int.negSucc 2623), (1858, 3712), (1859, Int.negSucc 6335), (1860, 9376), (1862, 9376), (1864, 3712),
  (1865, 2624), (1867, 6336), (1868, Int.negSucc 4687), (1870, Int.negSucc 4687), (1872, Int.negSucc 2743), (1873, 400), (1874, Int.negSucc 1155), (1875, Int.negSucc 215),
  (1876, 3144), (1878, 1156), (1879, 216), (1880, 1756), (1881, Int.negSucc 815), (1882, 756), (1883, 756), (1884, Int.negSucc 4959),
  (1885, 3788), (1886, Int.negSucc 755), (1887, Int.negSucc 755), (1888, Int.negSucc 266), (1890, 243), (1891, 352), (1892, Int.negSucc 976), (1894, 100),
  (1895, 877), (1896, Int.negSucc 585), (1899, 586), (1901, 982), (1903, 982), (1904, 852), (1905, Int.negSucc 339), (1906, 2124)
]

def block11 : SparseRow.Row := [
  (1907, Int.negSucc 2183), (1908, Int.negSucc 1651), (1909, 340), (1910, Int.negSucc 95), (1911, Int.negSucc 643), (1912, Int.negSucc 5287), (1913, 1172), (1914, Int.negSucc 4755),
  (1915, 68), (1916, Int.negSucc 199), (1917, Int.negSucc 1171), (1918, 2412), (1919, Int.negSucc 3211), (1921, Int.negSucc 991), (1922, Int.negSucc 3401), (1923, Int.negSucc 977),
  (1924, Int.negSucc 2171), (1925, 1180), (1926, Int.negSucc 1229), (1927, 1194), (1928, 2100), (1929, Int.negSucc 3091), (1930, Int.negSucc 5501), (1931, Int.negSucc 3077),
  (1932, 244), (1933, Int.negSucc 1235), (1934, Int.negSucc 3645), (1935, Int.negSucc 1221), (1937, Int.negSucc 13), (1938, Int.negSucc 13), (1939, Int.negSucc 127), (1941, 343),
  (1942, 343), (1945, Int.negSucc 601), (1946, Int.negSucc 601), (1947, 128), (1953, 1002), (1954, Int.negSucc 1685), (1955, Int.negSucc 315), (1956, 586),
  (1957, Int.negSucc 585), (1959, 586), (1960, 1960), (1961, Int.negSucc 957), (1962, Int.negSucc 1685), (1963, 1644), (1964, 586), (1965, Int.negSucc 585),
  (1967, 586), (1969, Int.negSucc 1863), (1971, 484), (1973, 1864), (1975, 88), (1977, Int.negSucc 1863), (1979, 728), (1981, 1864),
  (1983, Int.negSucc 2727), (1984, Int.negSucc 770), (1987, 771), (1988, Int.negSucc 14), (1991, 15), (1992, Int.negSucc 157), (1996, Int.negSucc 383), (1999, 226),
  (2001, 1712), (2003, Int.negSucc 1711), (2005, 3144), (2007, Int.negSucc 3143), (2008, 1272), (2009, Int.negSucc 1143), (2010, Int.negSucc 1607), (2011, 3680),
  (2012, Int.negSucc 1271), (2014, 1608), (2015, Int.negSucc 2535), (2016, 1509), (2017, Int.negSucc 242), (2018, 528), (2019, 243), (2020, 537),
  (2021, Int.negSucc 242), (2022, 528), (2023, 243), (2024, Int.negSucc 1114), (2025, 243), (2026, Int.negSucc 527), (2027, Int.negSucc 242), (2028, 1945),
  (2029, Int.negSucc 242), (2030, 528), (2031, 243), (2032, Int.negSucc 1557), (2033, Int.negSucc 317), (2034, 100), (2036, 143), (2041, Int.negSucc 317),
  (2042, 100), (2048, Int.negSucc 7031), (2051, Int.negSucc 7031), (2053, Int.negSucc 1263), (2054, 2288), (2055, Int.negSucc 1263), (2056, Int.negSucc 2055), (2059, Int.negSucc 2055),
  (2060, 1600), (2061, Int.negSucc 1263), (2062, 2288), (2063, 336), (2064, 664), (2066, Int.negSucc 1709), (2067, 586), (2068, Int.negSucc 207),
  (2070, 3052), (2071, Int.negSucc 99), (2072, Int.negSucc 1657), (2074, Int.negSucc 515), (2075, 586), (2076, 1644), (2078, Int.negSucc 2215), (2079, 100),
  (2080, Int.negSucc 99), (2081, 651), (2083, Int.negSucc 299), (2085, Int.negSucc 99), (2086, Int.negSucc 99), (2087, Int.negSucc 99), (2088, Int.negSucc 317), (2089, Int.negSucc 94)
]

def block12 : SparseRow.Row := [
  (2090, 959), (2091, 673), (2093, Int.negSucc 242), (2094, Int.negSucc 242), (2095, Int.negSucc 242), (2096, 4776), (2097, Int.negSucc 863), (2098, 576),
  (2099, 4944), (2100, 624), (2101, 688), (2102, Int.negSucc 2343), (2103, 112), (2104, 14328), (2105, Int.negSucc 1775), (2106, 3088),
  (2107, 12896), (2108, 1720), (2109, 1656), (2111, 2232), (2112, 2080), (2113, Int.negSucc 283), (2114, 750), (2115, 1274),
  (2116, 136), (2117, Int.negSucc 2227), (2118, 2694), (2119, Int.negSucc 669), (2120, Int.negSucc 1291), (2121, 1072), (2122, Int.negSucc 1537), (2123, Int.negSucc 485),
  (2124, 2952), (2125, 588), (2126, Int.negSucc 121), (2127, 2146), (2128, 285), (2132, 185), (2137, 318), (2138, Int.negSucc 99),
  (2140, Int.negSucc 1111), (2141, Int.negSucc 317), (2142, 100), (2144, 230), (2147, Int.negSucc 1371), (2148, 802), (2149, Int.negSucc 571), (2150, 572),
  (2151, Int.negSucc 1371), (2160, Int.negSucc 477), (2161, Int.negSucc 1657), (2162, Int.negSucc 1023), (2163, 2144), (2164, 322), (2165, Int.negSucc 857), (2166, Int.negSucc 223),
  (2167, 1344), (2168, Int.negSucc 4921), (2169, Int.negSucc 6101), (2170, Int.negSucc 5467), (2171, 6588), (2172, 2350), (2173, 3530), (2174, 2896),
  (2175, Int.negSucc 4015), (2177, Int.negSucc 284), (2178, Int.negSucc 284), (2179, Int.negSucc 284), (2181, Int.negSucc 184), (2182, Int.negSucc 184), (2183, Int.negSucc 184), (2184, 268),
  (2185, 880), (2186, 1298), (2187, 1112), (2188, Int.negSucc 267), (2189, 232), (2190, Int.negSucc 185), (2193, Int.negSucc 485), (2194, 742),
  (2197, Int.negSucc 485), (2198, 742), (2199, 572), (2208, Int.negSucc 5461), (2209, 486), (2210, Int.negSucc 1055), (2211, Int.negSucc 485), (2212, Int.negSucc 2145),
  (2213, 486), (2214, Int.negSucc 1055), (2215, Int.negSucc 485), (2216, 3502), (2217, Int.negSucc 485), (2218, 1056), (2219, 486), (2220, 502),
  (2221, Int.negSucc 485), (2222, 1056), (2223, 486), (2224, Int.negSucc 199), (2225, Int.negSucc 348), (2226, Int.negSucc 263), (2227, 371), (2229, Int.negSucc 348),
  (2230, Int.negSucc 463), (2231, 371), (2232, Int.negSucc 635), (2234, 636), (2236, 932), (2238, Int.negSucc 931), (2240, 340), (2243, 340),
  (2244, 572), (2247, 572), (2249, Int.negSucc 631), (2250, 1144), (2251, Int.negSucc 631), (2252, Int.negSucc 4231), (2253, Int.negSucc 631), (2254, 1144),
  (2255, Int.negSucc 4863), (2257, 892), (2258, Int.negSucc 342), (2259, 499), (2262, 143), (2263, Int.negSucc 614), (2265, Int.negSucc 1385), (2266, 343)
]

def block13 : SparseRow.Row := [
  (2267, Int.negSucc 2164), (2269, Int.negSucc 1307), (2270, 143), (2271, Int.negSucc 1922), (2272, Int.negSucc 242), (2276, 50), (2278, Int.negSucc 292), (2279, 293),
  (2280, Int.negSucc 342), (2284, Int.negSucc 136), (2285, 664), (2286, 50), (2287, 50), (2288, Int.negSucc 7823), (2289, 160), (2290, Int.negSucc 3887),
  (2291, Int.negSucc 6375), (2292, 7336), (2293, 3072), (2294, 7216), (2295, Int.negSucc 2271), (2296, 5536), (2297, 6640), (2299, 1176),
  (2300, 1504), (2301, Int.negSucc 5159), (2302, 1384), (2303, 5960)
]

end Binding9

end Brent.Paper2.ActualJacobianKernel
