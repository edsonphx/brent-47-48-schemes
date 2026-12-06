import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding4

def block0 : SparseRow.Row := [
  (0, Int.negSucc 17), (1, 16), (2, 156), (3, 50), (4, Int.negSucc 153), (5, 152), (6, 292), (7, 186),
  (8, 40), (9, Int.negSucc 37), (10, Int.negSucc 177), (11, Int.negSucc 71), (12, 100), (13, Int.negSucc 101), (14, 38), (15, Int.negSucc 67),
  (16, 24), (20, 10), (24, Int.negSucc 18), (25, 67), (29, 67), (32, 164), (33, Int.negSucc 163), (35, 164),
  (36, 68), (37, Int.negSucc 67), (39, 68), (40, Int.negSucc 29), (41, 68), (42, Int.negSucc 133), (43, Int.negSucc 33), (44, Int.negSucc 37),
  (46, 134), (47, Int.negSucc 33), (48, 302), (49, Int.negSucc 33), (50, 14), (51, 34), (52, Int.negSucc 233), (53, 34),
  (54, Int.negSucc 13), (55, Int.negSucc 33), (56, Int.negSucc 211), (57, 34), (58, Int.negSucc 13), (59, Int.negSucc 33), (60, 320), (61, Int.negSucc 33),
  (62, 14), (63, 34), (64, 88), (65, 105), (66, 17), (67, 34), (68, Int.negSucc 87), (69, Int.negSucc 70),
  (70, Int.negSucc 16), (73, 59), (75, 59), (77, 58), (79, 58), (81, Int.negSucc 107), (82, 36), (83, Int.negSucc 7),
  (84, Int.negSucc 135), (85, 108), (86, Int.negSucc 35), (87, Int.negSucc 127), (88, 304), (91, 304), (92, 168), (95, 168),
  (96, 59), (98, Int.negSucc 51), (100, Int.negSucc 58), (102, 86), (104, Int.negSucc 58), (106, 131), (108, Int.negSucc 58), (110, 213),
  (112, Int.negSucc 9), (114, 17), (115, Int.negSucc 16), (117, Int.negSucc 16), (120, Int.negSucc 9), (121, Int.negSucc 51), (122, 17), (123, Int.negSucc 16),
  (129, 608), (130, Int.negSucc 607), (132, Int.negSucc 535), (135, Int.negSucc 535), (137, 264), (138, Int.negSucc 263), (140, Int.negSucc 535), (143, Int.negSucc 535),
  (144, 118), (145, Int.negSucc 115), (147, Int.negSucc 129), (148, 118), (149, Int.negSucc 115), (150, Int.negSucc 235), (151, 106), (152, Int.negSucc 117),
  (153, Int.negSucc 115), (154, 90), (155, Int.negSucc 379), (156, Int.negSucc 117), (157, Int.negSucc 115), (158, 322), (159, Int.negSucc 147), (160, 17),
  (161, 7), (162, Int.negSucc 9), (164, 10), (166, Int.negSucc 9), (168, 17), (169, Int.negSucc 35), (170, Int.negSucc 35), (171, Int.negSucc 0),
  (172, 125), (173, 123), (175, 18), (176, 268), (177, 248), (178, Int.negSucc 329), (179, 282), (180, 268)
]

def block1 : SparseRow.Row := [
  (181, 248), (182, Int.negSucc 233), (183, 186), (186, Int.negSucc 353), (187, 422), (190, Int.negSucc 81), (191, 150), (192, Int.negSucc 85),
  (193, Int.negSucc 15), (194, Int.negSucc 11), (195, Int.negSucc 17), (196, 18), (197, Int.negSucc 51), (198, Int.negSucc 55), (199, 86), (200, Int.negSucc 207),
  (201, Int.negSucc 137), (202, Int.negSucc 133), (203, 104), (204, Int.negSucc 235), (205, Int.negSucc 165), (206, Int.negSucc 161), (207, 132), (209, 76),
  (210, 7), (211, 7), (213, 76), (214, 7), (215, 7), (216, Int.negSucc 58), (218, 59), (219, 59),
  (220, 58), (222, Int.negSucc 57), (223, Int.negSucc 57), (227, Int.negSucc 79), (231, 16), (233, 34), (234, 2), (237, 34),
  (238, 2), (239, 204), (240, 52), (241, 118), (242, Int.negSucc 121), (243, 16), (244, Int.negSucc 119), (245, Int.negSucc 185),
  (246, 190), (247, Int.negSucc 83), (248, Int.negSucc 141), (249, Int.negSucc 207), (250, 212), (251, Int.negSucc 105), (252, 34), (253, 100),
  (254, Int.negSucc 103), (255, Int.negSucc 1), (260, 88), (261, 88), (262, 17), (263, 17), (268, 88), (269, 71),
  (270, 17), (276, 30), (279, 168), (280, 254), (281, Int.negSucc 253), (282, 254), (284, Int.negSucc 29), (287, Int.negSucc 167),
  (289, Int.negSucc 57), (291, 44), (293, 58), (295, Int.negSucc 9), (297, 58), (299, 35), (301, 58), (303, 117),
  (305, Int.negSucc 33), (308, Int.negSucc 9), (310, 17), (311, Int.negSucc 16), (316, 10), (317, Int.negSucc 16), (318, Int.negSucc 16), (319, 17),
  (320, Int.negSucc 535), (321, 728), (322, 304), (323, Int.negSucc 1295), (325, 744), (327, Int.negSucc 743), (328, 536), (330, Int.negSucc 303),
  (331, 568), (333, Int.negSucc 471), (335, 472), (336, 100), (337, 170), (338, 174), (339, Int.negSucc 203), (340, Int.negSucc 167),
  (341, Int.negSucc 237), (342, Int.negSucc 241), (343, 272), (344, 214), (345, 284), (346, 288), (347, Int.negSucc 317), (348, 86),
  (349, 16), (350, 12), (351, 18), (352, 52), (355, Int.negSucc 49), (356, Int.negSucc 16), (359, 17), (363, 2),
  (371, 152), (373, 34), (374, 2), (379, 66), (381, 34), (382, 2), (385, 2), (386, Int.negSucc 121)
]

def block2 : SparseRow.Row := [
  (387, Int.negSucc 15), (389, Int.negSucc 1), (390, 122), (391, 16), (394, 138), (395, 138), (398, 234), (399, 234),
  (401, Int.negSucc 1), (403, Int.negSucc 33), (405, 70), (407, 34), (409, 98), (410, Int.negSucc 19), (411, 14), (412, Int.negSucc 19),
  (413, 116), (415, 34), (417, Int.negSucc 1), (418, 152), (419, 2), (420, Int.negSucc 31), (421, 34), (422, Int.negSucc 183),
  (423, Int.negSucc 33), (424, Int.negSucc 171), (425, 136), (427, Int.negSucc 169), (428, Int.negSucc 1), (429, Int.negSucc 33), (430, 102), (433, 17),
  (434, Int.negSucc 6), (435, Int.negSucc 16), (437, 17), (438, Int.negSucc 6), (439, Int.negSucc 16), (440, 243), (441, 17), (442, Int.negSucc 6),
  (443, Int.negSucc 16), (444, Int.negSucc 108), (445, Int.negSucc 16), (446, 7), (447, 17), (448, Int.negSucc 16), (449, Int.negSucc 75), (450, Int.negSucc 142),
  (451, Int.negSucc 108), (453, Int.negSucc 16), (454, Int.negSucc 16), (455, Int.negSucc 16), (456, 17), (457, 130), (458, 197), (459, 163),
  (465, 216), (466, Int.negSucc 71), (467, 16), (468, Int.negSucc 135), (471, Int.negSucc 135), (472, Int.negSucc 359), (473, 216), (474, Int.negSucc 71),
  (475, Int.negSucc 343), (476, Int.negSucc 135), (479, Int.negSucc 135), (480, Int.negSucc 93), (481, Int.negSucc 163), (482, Int.negSucc 167), (483, 198), (484, 162),
  (485, 232), (486, 236), (487, Int.negSucc 265), (488, 184), (489, 254), (490, 258), (491, Int.negSucc 287), (492, Int.negSucc 75),
  (493, Int.negSucc 145), (494, Int.negSucc 149), (495, 180), (497, Int.negSucc 33), (499, Int.negSucc 33), (500, 88), (501, 71), (502, 17),
  (508, Int.negSucc 87), (509, Int.negSucc 87), (510, Int.negSucc 16), (511, Int.negSucc 16), (513, Int.negSucc 33), (514, Int.negSucc 1), (519, Int.negSucc 185), (521, 34),
  (522, 2), (523, Int.negSucc 181), (527, 118), (529, 82), (530, Int.negSucc 33), (531, 48), (533, Int.negSucc 151), (534, 104),
  (535, Int.negSucc 151), (536, Int.negSucc 67), (537, 264), (538, 34), (539, 230), (541, 102), (542, 104), (543, 102),
  (544, Int.negSucc 19), (547, 36), (548, 20), (553, Int.negSucc 87), (554, Int.negSucc 87), (555, Int.negSucc 15), (556, 20), (557, 34),
  (558, 34), (561, Int.negSucc 3), (562, 86), (563, 52), (564, Int.negSucc 33), (568, Int.negSucc 89), (569, 86), (570, Int.negSucc 1)
]

def block3 : SparseRow.Row := [
  (571, 50), (572, Int.negSucc 33), (576, Int.negSucc 58), (580, 59), (582, Int.negSucc 33), (584, Int.negSucc 58), (586, Int.negSucc 60), (588, Int.negSucc 58),
  (590, Int.negSucc 74), (592, 117), (593, Int.negSucc 75), (594, Int.negSucc 123), (595, Int.negSucc 123), (596, Int.negSucc 16), (598, 17), (599, 17),
  (600, Int.negSucc 62), (601, 76), (602, 70), (603, 70), (608, 536), (611, 536), (613, 136), (614, Int.negSucc 135),
  (616, 536), (617, 360), (618, Int.negSucc 359), (619, 536), (621, 136), (622, Int.negSucc 135), (624, Int.negSucc 117), (626, 92),
  (628, Int.negSucc 117), (630, 396), (632, 118), (634, Int.negSucc 181), (636, 118), (638, Int.negSucc 481), (640, Int.negSucc 9), (642, 10),
  (644, Int.negSucc 9), (646, 10), (648, Int.negSucc 52), (649, 106), (650, 144), (651, 1), (653, Int.negSucc 105), (654, Int.negSucc 90),
  (655, Int.negSucc 0), (656, Int.negSucc 267), (659, Int.negSucc 267), (660, Int.negSucc 267), (661, Int.negSucc 135), (662, 136), (663, Int.negSucc 267), (672, Int.negSucc 105),
  (675, Int.negSucc 33), (676, 80), (678, Int.negSucc 47), (680, 95), (682, Int.negSucc 78), (683, 34), (684, Int.negSucc 46), (686, Int.negSucc 174),
  (688, Int.negSucc 16), (689, 25), (690, 17), (691, Int.negSucc 16), (697, Int.negSucc 7), (700, Int.negSucc 16), (704, 72), (705, 544),
  (706, Int.negSucc 479), (707, 200), (708, Int.negSucc 871), (709, 432), (710, Int.negSucc 359), (711, Int.negSucc 863), (713, 256), (714, Int.negSucc 319),
  (715, Int.negSucc 127), (716, Int.negSucc 263), (717, Int.negSucc 175), (718, 248), (719, Int.negSucc 255), (720, 158), (721, 224), (722, Int.negSucc 227),
  (723, 122), (724, Int.negSucc 225), (725, Int.negSucc 291), (726, 296), (727, Int.negSucc 189), (728, 272), (729, 338), (730, Int.negSucc 341),
  (731, 236), (732, 28), (733, Int.negSucc 37), (734, 42), (735, 64), (739, 2), (740, Int.negSucc 16), (743, 17),
  (744, 54), (747, Int.negSucc 55), (753, 30), (754, Int.negSucc 29), (755, 168), (756, Int.negSucc 33), (757, 34), (758, Int.negSucc 33),
  (760, Int.negSucc 89), (761, 120), (762, Int.negSucc 119), (763, 168), (764, Int.negSucc 33), (765, 34), (766, Int.negSucc 33), (768, Int.negSucc 211),
  (769, Int.negSucc 75), (770, Int.negSucc 13), (771, Int.negSucc 53), (772, 24), (773, Int.negSucc 311), (774, Int.negSucc 13), (775, Int.negSucc 53), (776, 190)
]

def block4 : SparseRow.Row := [
  (777, 106), (778, 14), (779, 14), (780, Int.negSucc 41), (781, Int.negSucc 125), (782, 14), (783, 14), (785, 108),
  (786, 91), (787, 1), (789, 106), (790, 108), (791, 18), (793, Int.negSucc 58), (794, Int.negSucc 58), (796, Int.negSucc 57),
  (798, 58), (800, Int.negSucc 227), (801, 68), (802, Int.negSucc 471), (803, 244), (804, Int.negSucc 35), (805, 68), (806, Int.negSucc 375),
  (807, 340), (808, Int.negSucc 295), (809, 40), (811, Int.negSucc 323), (812, 248), (813, 40), (814, 272), (815, Int.negSucc 51),
  (816, 18), (817, Int.negSucc 19), (818, 120), (819, 14), (820, Int.negSucc 285), (821, 284), (822, 424), (823, 318),
  (824, 72), (825, Int.negSucc 69), (826, Int.negSucc 209), (827, Int.negSucc 103), (828, 372), (829, Int.negSucc 369), (830, Int.negSucc 509), (831, Int.negSucc 403),
  (836, 91), (837, 106), (839, 1), (844, 74), (845, 106), (846, 17), (847, 1), (852, Int.negSucc 37),
  (854, 134), (855, Int.negSucc 33), (856, 254), (857, Int.negSucc 253), (859, 254), (860, 38), (862, Int.negSucc 133), (863, 34),
  (866, Int.negSucc 33), (867, Int.negSucc 33), (868, Int.negSucc 153), (869, 84), (870, 258), (871, 84), (873, Int.negSucc 89), (874, 34),
  (875, Int.negSucc 55), (876, 154), (877, Int.negSucc 169), (878, Int.negSucc 257), (879, Int.negSucc 169), (880, 145), (881, Int.negSucc 90), (882, Int.negSucc 158),
  (883, Int.negSucc 124), (884, 321), (885, 303), (886, Int.negSucc 124), (887, 127), (888, Int.negSucc 56), (889, 71), (890, 71),
  (891, 105), (892, 287), (893, 303), (894, Int.negSucc 90), (895, 127), (897, 34), (898, 86), (899, Int.negSucc 119),
  (900, 206), (901, Int.negSucc 201), (903, 68), (904, Int.negSucc 253), (905, 220), (906, Int.negSucc 303), (907, 84), (908, Int.negSucc 205),
  (909, 202), (910, Int.negSucc 33), (911, Int.negSucc 33), (912, 142), (913, Int.negSucc 139), (915, 106), (916, Int.negSucc 161), (917, 164),
  (918, Int.negSucc 303), (919, Int.negSucc 197), (920, Int.negSucc 51), (921, 50), (922, 90), (923, Int.negSucc 15), (924, 248), (925, Int.negSucc 249),
  (926, 390), (927, 284), (928, 34), (930, Int.negSucc 33), (932, 17), (933, Int.negSucc 105), (934, Int.negSucc 107), (935, Int.negSucc 0)
]

def block5 : SparseRow.Row := [
  (941, 106), (942, 91), (943, 1), (945, Int.negSucc 33), (946, 182), (950, 186), (953, 34), (958, Int.negSucc 117),
  (960, Int.negSucc 117), (962, 14), (964, 118), (966, Int.negSucc 81), (968, 118), (970, Int.negSucc 103), (972, Int.negSucc 117), (974, Int.negSucc 3),
  (977, 24), (979, 24), (981, 10), (983, 10), (984, 88), (985, 52), (986, 17), (987, Int.negSucc 18),
  (988, 88), (989, 71), (990, 17), (993, 328), (994, Int.negSucc 327), (997, 136), (998, Int.negSucc 135), (1000, 268),
  (1003, 268), (1004, Int.negSucc 267), (1005, Int.negSucc 135), (1006, 136), (1007, Int.negSucc 267), (1009, 152), (1010, 108), (1011, Int.negSucc 219),
  (1012, Int.negSucc 235), (1013, 14), (1014, Int.negSucc 269), (1015, 20), (1016, 182), (1017, 84), (1018, 290), (1019, Int.negSucc 151),
  (1020, 18), (1021, 14), (1022, Int.negSucc 15), (1023, 20), (1024, 54), (1025, Int.negSucc 33), (1026, Int.negSucc 33), (1027, Int.negSucc 69),
  (1028, 14), (1029, Int.negSucc 33), (1030, Int.negSucc 33), (1031, Int.negSucc 33), (1032, 2), (1033, Int.negSucc 85), (1034, Int.negSucc 85), (1035, Int.negSucc 17),
  (1036, 20), (1037, 34), (1038, 34), (1040, 34), (1042, Int.negSucc 117), (1047, Int.negSucc 47), (1048, 34), (1050, Int.negSucc 119),
  (1051, 88), (1055, Int.negSucc 47), (1057, 58), (1059, 75), (1061, Int.negSucc 57), (1063, Int.negSucc 108), (1065, 58), (1067, 14),
  (1069, 58), (1076, Int.negSucc 70), (1077, 76), (1078, 78), (1079, 78), (1084, Int.negSucc 53), (1085, 76), (1086, 61),
  (1087, 61), (1092, Int.negSucc 535), (1094, 304), (1095, Int.negSucc 567), (1097, 1016), (1099, Int.negSucc 1015), (1100, 536), (1102, Int.negSucc 303),
  (1103, 568), (1104, Int.negSucc 33), (1105, 32), (1106, 108), (1107, 2), (1108, Int.negSucc 33), (1109, 36), (1110, Int.negSucc 175),
  (1111, Int.negSucc 69), (1112, Int.negSucc 155), (1113, 154), (1114, Int.negSucc 13), (1115, Int.negSucc 119), (1116, Int.negSucc 183), (1117, 182), (1118, Int.negSucc 41),
  (1119, Int.negSucc 147), (1120, Int.negSucc 6), (1121, Int.negSucc 75), (1124, 41), (1125, 76), (1126, Int.negSucc 33), (1127, Int.negSucc 33), (1128, 59),
  (1130, Int.negSucc 58), (1131, Int.negSucc 58), (1132, 58), (1134, Int.negSucc 57), (1135, Int.negSucc 57), (1137, 34), (1138, Int.negSucc 67), (1141, Int.negSucc 33)
]

def block6 : SparseRow.Row := [
  (1146, 152), (1150, 84), (1153, 68), (1154, 120), (1155, Int.negSucc 187), (1157, Int.negSucc 67), (1158, Int.negSucc 119), (1159, 188),
  (1160, Int.negSucc 21), (1161, Int.negSucc 19), (1162, 90), (1163, Int.negSucc 51), (1164, Int.negSucc 117), (1165, Int.negSucc 115), (1166, 90), (1167, Int.negSucc 51),
  (1169, Int.negSucc 69), (1171, Int.negSucc 33), (1173, Int.negSucc 69), (1175, Int.negSucc 33), (1176, 68), (1177, 30), (1178, Int.negSucc 87), (1179, Int.negSucc 53),
  (1180, Int.negSucc 13), (1181, Int.negSucc 81), (1182, 34), (1185, Int.negSucc 31), (1186, 14), (1187, Int.negSucc 47), (1188, 32), (1190, 18),
  (1191, 16), (1192, 172), (1193, Int.negSucc 169), (1194, 188), (1195, Int.negSucc 101), (1196, 2), (1198, 18), (1200, Int.negSucc 251),
  (1201, 250), (1202, Int.negSucc 109), (1203, Int.negSucc 215), (1204, Int.negSucc 251), (1205, 250), (1206, Int.negSucc 109), (1207, Int.negSucc 215), (1208, 234),
  (1209, Int.negSucc 235), (1210, 376), (1211, 270), (1212, 34), (1213, Int.negSucc 31), (1214, Int.negSucc 107), (1215, Int.negSucc 1), (1217, 24),
  (1218, 24), (1219, 24), (1221, 10), (1222, 10), (1223, 10), (1224, Int.negSucc 16), (1225, 14), (1226, Int.negSucc 52),
  (1227, Int.negSucc 18), (1228, Int.negSucc 16), (1229, 33), (1230, Int.negSucc 33), (1234, Int.negSucc 163), (1238, Int.negSucc 67), (1241, Int.negSucc 33), (1242, 68),
  (1245, 34), (1248, 34), (1249, Int.negSucc 439), (1251, Int.negSucc 19), (1252, 34), (1253, Int.negSucc 607), (1255, Int.negSucc 19), (1256, 34),
  (1257, Int.negSucc 189), (1259, Int.negSucc 19), (1260, 34), (1261, Int.negSucc 353), (1263, Int.negSucc 19), (1267, Int.negSucc 17), (1271, Int.negSucc 17), (1273, 59),
  (1274, 59), (1277, Int.negSucc 57), (1278, Int.negSucc 57), (1280, Int.negSucc 159), (1282, Int.negSucc 159), (1284, 32), (1286, 32), (1289, Int.negSucc 27),
  (1290, 364), (1291, Int.negSucc 391), (1292, 408), (1293, Int.negSucc 27), (1294, 772), (1295, Int.negSucc 391), (1296, Int.negSucc 99), (1297, 98),
  (1298, 190), (1299, 84), (1300, Int.negSucc 167), (1301, 166), (1302, 190), (1303, 84), (1304, 304), (1305, Int.negSucc 303),
  (1306, 134), (1307, 134), (1308, Int.negSucc 31), (1309, 32), (1310, Int.negSucc 69), (1311, Int.negSucc 69), (1312, 68), (1314, Int.negSucc 33),
  (1318, 34), (1320, Int.negSucc 17), (1321, 114), (1322, Int.negSucc 19), (1323, 14), (1325, 134), (1327, 34), (1328, Int.negSucc 83)
]

def block7 : SparseRow.Row := [
  (1329, 48), (1330, 100), (1331, Int.negSucc 81), (1332, Int.negSucc 35), (1334, 52), (1335, Int.negSucc 33), (1336, Int.negSucc 1), (1338, 234),
  (1340, 2), (1342, Int.negSucc 233), (1344, Int.negSucc 57), (1345, 60), (1346, Int.negSucc 79), (1347, 26), (1348, Int.negSucc 9), (1349, 8),
  (1350, 148), (1351, 42), (1352, Int.negSucc 99), (1353, 98), (1354, 238), (1355, 132), (1356, Int.negSucc 263), (1357, 262),
  (1358, 402), (1359, 296), (1360, 10), (1362, Int.negSucc 16), (1363, 17), (1364, Int.negSucc 9), (1365, Int.negSucc 33), (1366, 17),
  (1367, Int.negSucc 16), (1369, Int.negSucc 58), (1373, Int.negSucc 57), (1377, Int.negSucc 37), (1378, 134), (1379, 4), (1380, 68), (1381, Int.negSucc 29),
  (1382, Int.negSucc 133), (1383, 64), (1384, Int.negSucc 151), (1385, 152), (1387, Int.negSucc 151), (1388, Int.negSucc 83), (1389, 84), (1391, Int.negSucc 83),
  (1393, 116), (1395, Int.negSucc 61), (1397, 116), (1399, Int.negSucc 229), (1401, 116), (1403, 188), (1405, 116), (1407, 24),
  (1409, 10), (1410, 10), (1413, 10), (1414, 10), (1417, 53), (1418, 53), (1419, 18), (1423, Int.negSucc 17),
  (1424, Int.negSucc 267), (1425, 136), (1426, 152), (1427, Int.negSucc 419), (1428, Int.negSucc 267), (1430, 152), (1431, Int.negSucc 283), (1440, 34),
  (1441, Int.negSucc 113), (1443, Int.negSucc 19), (1444, Int.negSucc 33), (1445, 46), (1447, 20), (1448, 34), (1451, Int.negSucc 19), (1452, Int.negSucc 33),
  (1453, 300), (1455, 20), (1456, 27), (1459, Int.negSucc 24), (1460, 7), (1463, Int.negSucc 8), (1464, 59), (1467, Int.negSucc 58),
  (1468, 58), (1471, Int.negSucc 57), (1473, 28), (1474, Int.negSucc 363), (1475, 392), (1476, Int.negSucc 135), (1477, Int.negSucc 27), (1478, 228),
  (1479, Int.negSucc 391), (1480, 304), (1482, 304), (1484, 168), (1486, 168), (1488, Int.negSucc 67), (1489, 152), (1490, 40),
  (1491, Int.negSucc 219), (1493, Int.negSucc 153), (1494, Int.negSucc 33), (1495, 188), (1496, Int.negSucc 21), (1497, Int.negSucc 151), (1498, Int.negSucc 129), (1499, 220),
  (1500, Int.negSucc 85), (1501, 154), (1502, Int.negSucc 51), (1503, Int.negSucc 187), (1504, Int.negSucc 15), (1505, 2), (1506, 2), (1507, Int.negSucc 31),
  (1508, 160), (1509, 142), (1510, 36), (1511, Int.negSucc 33), (1512, Int.negSucc 67), (1513, 54), (1514, 54), (1515, 20)
]

def block8 : SparseRow.Row := [
  (1516, Int.negSucc 159), (1517, Int.negSucc 175), (1518, Int.negSucc 35), (1523, Int.negSucc 81), (1524, 34), (1526, Int.negSucc 117), (1527, Int.negSucc 33), (1530, 36),
  (1531, Int.negSucc 135), (1532, Int.negSucc 33), (1534, 84), (1536, Int.negSucc 261), (1537, Int.negSucc 195), (1538, 192), (1539, Int.negSucc 297), (1540, 194),
  (1541, 128), (1542, Int.negSucc 123), (1543, 230), (1544, 104), (1545, 38), (1546, Int.negSucc 33), (1547, 140), (1548, Int.negSucc 59),
  (1549, Int.negSucc 125), (1550, 130), (1551, Int.negSucc 23), (1552, Int.negSucc 9), (1554, 17), (1555, Int.negSucc 16), (1556, Int.negSucc 9), (1558, 17),
  (1559, Int.negSucc 16), (1561, 59), (1565, Int.negSucc 57), (1568, Int.negSucc 79), (1569, 80), (1570, Int.negSucc 79), (1572, 16), (1573, Int.negSucc 15),
  (1574, 16), (1577, 30), (1578, Int.negSucc 29), (1579, 168), (1580, 204), (1581, Int.negSucc 173), (1582, 174), (1583, 168),
  (1584, 118), (1585, Int.negSucc 115), (1586, 130), (1588, Int.negSucc 117), (1589, 116), (1590, Int.negSucc 129), (1592, Int.negSucc 117), (1593, Int.negSucc 115),
  (1594, Int.negSucc 39), (1595, Int.negSucc 113), (1596, 118), (1597, 116), (1598, 216), (1599, Int.negSucc 253), (1600, Int.negSucc 6), (1601, 17),
  (1603, 24), (1605, 10), (1607, 10), (1609, 17), (1610, 17), (1611, 32), (1612, 71), (1613, 105),
  (1615, 34), (1617, 328), (1618, Int.negSucc 79), (1619, Int.negSucc 179), (1621, 136), (1622, Int.negSucc 151), (1623, Int.negSucc 51), (1624, 268),
  (1625, Int.negSucc 83), (1626, Int.negSucc 235), (1627, 520), (1628, Int.negSucc 267), (1629, 84), (1631, Int.negSucc 283), (1633, 68), (1634, 20),
  (1635, Int.negSucc 87), (1637, 68), (1638, Int.negSucc 47), (1639, Int.negSucc 19), (1640, 250), (1641, 252), (1642, 326), (1643, Int.negSucc 287),
  (1644, Int.negSucc 185), (1645, Int.negSucc 187), (1646, Int.negSucc 53), (1647, 16), (1650, 34), (1654, 34), (1656, 86), (1657, Int.negSucc 45),
  (1658, 88), (1659, 54), (1660, Int.negSucc 33), (1661, 100), (1662, Int.negSucc 33), (1664, 50), (1665, Int.negSucc 47), (1666, 66),
  (1667, 32), (1668, 2), (1670, 18), (1671, Int.negSucc 15), (1672, Int.negSucc 31), (1674, Int.negSucc 17), (1676, 32), (1678, 18),
  (1680, Int.negSucc 69), (1681, 68), (1682, 72), (1683, Int.negSucc 33), (1684, Int.negSucc 237), (1685, 236), (1686, Int.negSucc 95), (1687, Int.negSucc 201)
]

def block9 : SparseRow.Row := [
  (1688, 180), (1689, Int.negSucc 181), (1690, 322), (1691, 216), (1692, 16), (1693, Int.negSucc 17), (1694, 158), (1695, 52),
  (1699, Int.negSucc 17), (1701, Int.negSucc 16), (1702, Int.negSucc 16), (1705, Int.negSucc 51), (1706, Int.negSucc 51), (1707, Int.negSucc 17), (1714, 152), (1717, Int.negSucc 33),
  (1722, 66), (1725, Int.negSucc 33), (1728, 17), (1729, Int.negSucc 242), (1731, Int.negSucc 9), (1732, 17), (1733, Int.negSucc 242), (1735, Int.negSucc 9),
  (1736, 17), (1739, Int.negSucc 9), (1740, Int.negSucc 16), (1741, 134), (1743, 10), (1748, Int.negSucc 16), (1749, 233), (1750, 166),
  (1751, 200), (1756, Int.negSucc 16), (1757, 216), (1758, 149), (1759, 183), (1765, Int.negSucc 55), (1766, 728), (1767, Int.negSucc 783),
  (1768, 1016), (1770, 1016), (1773, 56), (1774, Int.negSucc 727), (1775, 784), (1777, Int.negSucc 242), (1778, Int.negSucc 16), (1779, Int.negSucc 159),
  (1781, Int.negSucc 358), (1782, 17), (1783, 106), (1786, Int.negSucc 16), (1787, Int.negSucc 220), (1789, 250), (1790, Int.negSucc 16), (1791, Int.negSucc 214),
  (1793, 17), (1794, 17), (1795, 17), (1796, 17), (1797, 86), (1801, 17), (1802, 17), (1803, 17),
  (1804, 41), (1805, 91), (1806, Int.negSucc 33), (1808, 936), (1809, Int.negSucc 943), (1810, 1016), (1811, 944), (1812, Int.negSucc 663),
  (1813, Int.negSucc 1215), (1814, Int.negSucc 1447), (1815, 1920), (1816, 248), (1817, Int.negSucc 1271), (1818, 328), (1819, 1272), (1820, 528),
  (1821, 1352), (1822, 1312), (1823, Int.negSucc 2055), (1824, 17), (1825, 13), (1827, Int.negSucc 9), (1828, 17), (1829, 81),
  (1831, Int.negSucc 9), (1832, Int.negSucc 16), (1833, Int.negSucc 23), (1835, 10), (1836, 17), (1837, Int.negSucc 45), (1839, Int.negSucc 9), (1840, 34),
  (1845, Int.negSucc 66), (1852, 17), (1853, 67), (1857, 56), (1858, Int.negSucc 727), (1859, 784), (1860, Int.negSucc 743), (1862, Int.negSucc 743),
  (1864, Int.negSucc 727), (1865, Int.negSucc 55), (1867, Int.negSucc 783), (1868, 472), (1870, 472), (1872, 136), (1874, 14), (1875, 54),
  (1876, Int.negSucc 135), (1878, Int.negSucc 13), (1879, Int.negSucc 53), (1880, Int.negSucc 113), (1881, Int.negSucc 45), (1882, Int.negSucc 13), (1883, Int.negSucc 13), (1884, 290),
  (1885, Int.negSucc 321), (1886, 14), (1887, 14), (1888, Int.negSucc 51), (1890, Int.negSucc 16), (1891, 37), (1892, 88), (1895, Int.negSucc 87)
]

def block10 : SparseRow.Row := [
  (1896, 59), (1899, Int.negSucc 58), (1901, Int.negSucc 57), (1903, Int.negSucc 57), (1904, Int.negSucc 87), (1905, Int.negSucc 39), (1906, Int.negSucc 355), (1907, 296),
  (1908, 88), (1909, 40), (1910, 124), (1911, Int.negSucc 63), (1912, 372), (1913, Int.negSucc 67), (1914, 464), (1915, Int.negSucc 91),
  (1916, 100), (1917, 68), (1918, Int.negSucc 227), (1919, 328), (1921, Int.negSucc 1), (1922, 138), (1923, 32), (1924, 168),
  (1925, Int.negSucc 169), (1926, Int.negSucc 29), (1927, Int.negSucc 135), (1928, Int.negSucc 249), (1929, 248), (1930, 388), (1931, 282), (1932, Int.negSucc 85),
  (1933, 84), (1934, 224), (1935, 118), (1937, Int.negSucc 8), (1938, Int.negSucc 8), (1939, Int.negSucc 17), (1941, Int.negSucc 16), (1942, Int.negSucc 16),
  (1945, 63), (1946, 63), (1947, 18), (1953, Int.negSucc 37), (1954, 134), (1955, 4), (1956, Int.negSucc 33), (1957, 34),
  (1959, Int.negSucc 33), (1960, Int.negSucc 89), (1961, 52), (1962, 134), (1963, Int.negSucc 85), (1964, Int.negSucc 33), (1965, 34), (1967, Int.negSucc 33),
  (1969, 116), (1971, 4), (1973, Int.negSucc 115), (1975, Int.negSucc 71), (1977, 116), (1979, 118), (1981, Int.negSucc 115), (1983, 182),
  (1984, 24), (1987, Int.negSucc 23), (1988, 10), (1991, Int.negSucc 9), (1992, 2), (1996, 21), (1999, Int.negSucc 18), (2001, Int.negSucc 327),
  (2003, 328), (2005, Int.negSucc 135), (2007, 136), (2008, Int.negSucc 267), (2009, 136), (2010, 152), (2011, Int.negSucc 419), (2012, 268),
  (2014, Int.negSucc 151), (2015, 284), (2016, Int.negSucc 70), (2017, 17), (2018, Int.negSucc 6), (2019, Int.negSucc 16), (2020, Int.negSucc 2), (2021, 17),
  (2022, Int.negSucc 6), (2023, Int.negSucc 16), (2024, 60), (2025, Int.negSucc 16), (2026, 7), (2027, 17), (2028, Int.negSucc 129), (2029, 17),
  (2030, Int.negSucc 6), (2031, Int.negSucc 16), (2032, 52), (2033, 67), (2036, Int.negSucc 16), (2041, 67), (2048, 608), (2051, 608),
  (2053, 216), (2054, Int.negSucc 71), (2055, 16), (2056, 264), (2059, 264), (2061, 216), (2062, Int.negSucc 71), (2063, 16),
  (2064, Int.negSucc 40), (2066, 165), (2067, Int.negSucc 33), (2068, 77), (2070, Int.negSucc 212), (2072, 202), (2074, 104), (2075, Int.negSucc 33),
  (2076, Int.negSucc 185), (2078, 104), (2081, Int.negSucc 68), (2088, 42), (2089, 55), (2090, Int.negSucc 70), (2091, Int.negSucc 36), (2093, 17)
]

def block11 : SparseRow.Row := [
  (2094, 17), (2095, 17), (2096, Int.negSucc 743), (2097, Int.negSucc 183), (2098, 256), (2099, Int.negSucc 735), (2100, Int.negSucc 55), (2101, Int.negSucc 71),
  (2102, 136), (2103, 72), (2104, Int.negSucc 1431), (2105, 144), (2106, Int.negSucc 71), (2107, Int.negSucc 1423), (2108, Int.negSucc 79), (2109, Int.negSucc 63),
  (2111, Int.negSucc 207), (2112, Int.negSucc 19), (2113, 46), (2114, Int.negSucc 49), (2115, Int.negSucc 55), (2116, 116), (2117, 182), (2118, Int.negSucc 185),
  (2119, 80), (2120, Int.negSucc 1), (2121, Int.negSucc 67), (2122, 72), (2123, 34), (2124, Int.negSucc 137), (2125, Int.negSucc 71), (2126, 68),
  (2127, Int.negSucc 173), (2128, 10), (2132, 10), (2137, Int.negSucc 66), (2140, 53), (2141, 67), (2144, 30), (2147, 168),
  (2148, Int.negSucc 37), (2149, 68), (2150, Int.negSucc 67), (2151, 168), (2160, Int.negSucc 17), (2161, 52), (2162, 56), (2163, Int.negSucc 85),
  (2164, Int.negSucc 17), (2165, 52), (2166, 56), (2167, Int.negSucc 85), (2168, 468), (2169, 538), (2170, 542), (2171, Int.negSucc 571),
  (2172, Int.negSucc 199), (2173, Int.negSucc 269), (2174, Int.negSucc 273), (2175, 304), (2177, Int.negSucc 9), (2178, Int.negSucc 9), (2179, Int.negSucc 9), (2181, Int.negSucc 9),
  (2182, Int.negSucc 9), (2183, Int.negSucc 9), (2184, Int.negSucc 16), (2185, Int.negSucc 19), (2186, Int.negSucc 86), (2187, Int.negSucc 52), (2188, 17), (2189, Int.negSucc 32),
  (2190, 34), (2193, 34), (2194, 2), (2197, 34), (2198, 2), (2199, Int.negSucc 67), (2208, 428), (2209, Int.negSucc 33),
  (2210, 14), (2211, 34), (2212, 124), (2213, Int.negSucc 33), (2214, 14), (2215, 34), (2216, Int.negSucc 337), (2217, 34),
  (2218, Int.negSucc 13), (2219, Int.negSucc 33), (2220, Int.negSucc 37), (2221, 34), (2222, Int.negSucc 13), (2223, Int.negSucc 33), (2225, 106), (2226, 91),
  (2227, 1), (2229, 106), (2230, 91), (2231, 1), (2232, 59), (2234, Int.negSucc 58), (2236, Int.negSucc 57), (2238, 58),
  (2240, Int.negSucc 159), (2243, Int.negSucc 159), (2244, 32), (2247, 32), (2249, 108), (2250, Int.negSucc 35), (2251, 8), (2252, 408),
  (2253, 108), (2254, Int.negSucc 35), (2255, 416), (2257, Int.negSucc 47), (2258, 17), (2259, Int.negSucc 30), (2262, Int.negSucc 16), (2263, 85),
  (2265, 59), (2266, Int.negSucc 16), (2267, 110), (2269, 127), (2270, Int.negSucc 16), (2271, 212), (2272, 17), (2278, 17)
]

def block12 : SparseRow.Row := [
  (2279, Int.negSucc 16), (2280, 17), (2284, 28), (2285, 9), (2288, 856), (2289, Int.negSucc 439), (2290, 72), (2291, 1144),
  (2292, Int.negSucc 583), (2293, Int.negSucc 167), (2294, Int.negSucc 503), (2295, 168), (2296, Int.negSucc 783), (2297, Int.negSucc 359), (2299, Int.negSucc 343), (2300, 24),
  (2301, 440), (2302, 104), (2303, Int.negSucc 439)
]

end Binding4

end Brent.Paper2.ActualJacobianKernel
