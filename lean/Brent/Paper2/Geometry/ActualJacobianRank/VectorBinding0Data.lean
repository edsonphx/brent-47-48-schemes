import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding0

def block0 : SparseRow.Row := [
  (0, Int.negSucc 11), (1, 4), (2, Int.negSucc 15), (4, 4), (5, Int.negSucc 11), (6, Int.negSucc 31), (7, Int.negSucc 15), (8, 10),
  (9, Int.negSucc 1), (10, 18), (11, 2), (12, Int.negSucc 9), (13, 2), (14, Int.negSucc 17), (15, Int.negSucc 1), (16, Int.negSucc 3),
  (24, 4), (25, Int.negSucc 1), (29, Int.negSucc 1), (32, Int.negSucc 3), (33, 4), (35, Int.negSucc 3), (36, Int.negSucc 7), (37, 8),
  (39, Int.negSucc 7), (41, Int.negSucc 7), (42, 4), (43, 4), (44, 8), (46, Int.negSucc 3), (47, 4), (48, Int.negSucc 21),
  (49, 4), (50, Int.negSucc 3), (51, Int.negSucc 3), (52, 14), (53, Int.negSucc 3), (54, 4), (55, 4), (56, 12),
  (57, Int.negSucc 3), (58, 4), (59, 4), (60, Int.negSucc 19), (61, 4), (62, Int.negSucc 3), (63, Int.negSucc 3), (64, Int.negSucc 2),
  (65, Int.negSucc 4), (66, Int.negSucc 1), (67, Int.negSucc 3), (68, 3), (69, 1), (70, 2), (73, Int.negSucc 3), (75, Int.negSucc 3),
  (77, Int.negSucc 7), (79, Int.negSucc 7), (81, 8), (82, Int.negSucc 15), (83, 8), (84, 16), (85, Int.negSucc 7), (86, 16),
  (87, 8), (88, Int.negSucc 23), (91, Int.negSucc 23), (92, Int.negSucc 7), (95, Int.negSucc 7), (96, Int.negSucc 3), (98, 12), (100, 4),
  (102, Int.negSucc 15), (104, 4), (106, Int.negSucc 20), (108, 4), (110, Int.negSucc 22), (114, Int.negSucc 1), (115, 2), (117, 2),
  (121, 12), (122, Int.negSucc 1), (123, 2), (129, Int.negSucc 47), (130, 48), (132, 16), (135, 16), (137, Int.negSucc 23),
  (138, 24), (140, 16), (143, 16), (144, Int.negSucc 7), (145, 16), (148, Int.negSucc 7), (149, 16), (150, 16),
  (151, Int.negSucc 15), (152, 8), (153, 16), (154, Int.negSucc 9), (155, 10), (156, 8), (157, 16), (158, Int.negSucc 21),
  (159, Int.negSucc 1), (160, Int.negSucc 1), (161, Int.negSucc 1), (168, Int.negSucc 1), (169, 6), (170, 6), (171, Int.negSucc 3), (172, Int.negSucc 4),
  (173, Int.negSucc 2), (175, 2), (176, Int.negSucc 7), (177, 12), (179, Int.negSucc 11), (180, Int.negSucc 7), (181, 12), (182, 4),
  (183, Int.negSucc 15), (186, 4), (187, Int.negSucc 11), (190, Int.negSucc 7), (192, Int.negSucc 3), (193, Int.negSucc 3), (194, Int.negSucc 7), (195, 8)
]

def block1 : SparseRow.Row := [
  (196, 12), (197, 12), (198, 16), (199, Int.negSucc 15), (200, 18), (201, 18), (202, 14), (203, Int.negSucc 13),
  (204, 6), (205, 6), (206, 2), (207, Int.negSucc 1), (209, Int.negSucc 5), (210, Int.negSucc 1), (211, Int.negSucc 1), (213, Int.negSucc 5),
  (214, Int.negSucc 1), (215, Int.negSucc 1), (216, 4), (218, Int.negSucc 3), (219, Int.negSucc 3), (220, Int.negSucc 7), (222, 8), (223, 8),
  (231, 4), (233, Int.negSucc 3), (234, 8), (237, Int.negSucc 3), (238, 8), (239, Int.negSucc 3), (240, 8), (241, Int.negSucc 7),
  (242, 12), (243, 4), (245, 16), (246, Int.negSucc 19), (247, 4), (248, 2), (249, 18), (250, Int.negSucc 21),
  (251, 6), (252, 6), (253, Int.negSucc 9), (254, 14), (255, 2), (260, Int.negSucc 2), (261, Int.negSucc 2), (262, Int.negSucc 1),
  (263, Int.negSucc 1), (268, Int.negSucc 2), (269, Int.negSucc 0), (270, Int.negSucc 1), (279, Int.negSucc 7), (280, Int.negSucc 13), (281, 14), (282, Int.negSucc 13),
  (287, 8), (289, 8), (291, 1), (293, Int.negSucc 7), (295, Int.negSucc 4), (297, Int.negSucc 7), (299, Int.negSucc 9), (301, Int.negSucc 7),
  (303, Int.negSucc 11), (305, 4), (310, Int.negSucc 1), (311, 2), (317, 2), (318, 2), (319, Int.negSucc 1), (320, 16),
  (321, Int.negSucc 7), (322, Int.negSucc 23), (323, 16), (325, Int.negSucc 63), (327, 64), (328, Int.negSucc 15), (330, 24), (331, Int.negSucc 7),
  (333, 32), (335, Int.negSucc 31), (338, Int.negSucc 3), (339, 4), (340, 8), (341, 8), (342, 12), (343, Int.negSucc 11),
  (344, 6), (345, 6), (346, 2), (347, Int.negSucc 1), (348, Int.negSucc 5), (349, Int.negSucc 5), (350, Int.negSucc 1), (351, 2),
  (352, Int.negSucc 11), (355, 10), (356, 2), (359, Int.negSucc 1), (363, Int.negSucc 1), (371, Int.negSucc 11), (373, Int.negSucc 3), (374, 8),
  (379, Int.negSucc 5), (381, Int.negSucc 3), (382, 8), (385, 8), (386, 12), (387, Int.negSucc 3), (389, Int.negSucc 7), (390, Int.negSucc 11),
  (391, 4), (392, Int.negSucc 9), (393, 10), (394, Int.negSucc 27), (395, Int.negSucc 27), (396, Int.negSucc 9), (397, 10), (398, Int.negSucc 23),
  (399, Int.negSucc 23), (401, Int.negSucc 7), (403, 4), (407, Int.negSucc 3), (409, Int.negSucc 7), (411, Int.negSucc 3), (413, Int.negSucc 15), (415, Int.negSucc 3)
]

def block2 : SparseRow.Row := [
  (417, 2), (418, Int.negSucc 11), (419, Int.negSucc 1), (420, 2), (421, Int.negSucc 3), (422, 14), (423, 4), (424, 12),
  (425, Int.negSucc 5), (427, 10), (428, 2), (429, 4), (430, Int.negSucc 1), (433, Int.negSucc 1), (434, 2), (435, 2),
  (437, Int.negSucc 1), (438, 2), (439, 2), (440, Int.negSucc 12), (441, Int.negSucc 1), (442, 2), (443, 2), (444, 9),
  (445, 2), (446, Int.negSucc 1), (447, Int.negSucc 1), (448, 2), (449, 6), (450, 8), (451, 4), (453, 2),
  (454, 2), (455, 2), (456, Int.negSucc 1), (457, Int.negSucc 9), (458, Int.negSucc 11), (459, Int.negSucc 7), (465, Int.negSucc 15), (466, 32),
  (467, Int.negSucc 15), (468, 16), (471, 16), (472, 40), (473, Int.negSucc 15), (474, 32), (475, 24), (476, 16),
  (479, 16), (480, 4), (481, 4), (482, 8), (483, Int.negSucc 7), (484, Int.negSucc 11), (485, Int.negSucc 11), (486, Int.negSucc 15),
  (487, 16), (488, Int.negSucc 13), (489, Int.negSucc 13), (490, Int.negSucc 17), (491, 18), (492, 6), (493, 6), (494, 10),
  (495, Int.negSucc 9), (497, 4), (499, 4), (500, Int.negSucc 2), (501, Int.negSucc 0), (502, Int.negSucc 1), (508, 3), (509, 3),
  (510, 2), (511, 2), (513, 4), (514, Int.negSucc 7), (519, 16), (521, Int.negSucc 3), (522, 8), (523, 2),
  (527, Int.negSucc 7), (529, Int.negSucc 11), (530, 4), (531, Int.negSucc 7), (533, 12), (534, Int.negSucc 23), (535, 12), (536, 8),
  (537, Int.negSucc 13), (538, Int.negSucc 3), (539, Int.negSucc 9), (541, Int.negSucc 1), (542, Int.negSucc 23), (543, Int.negSucc 1), (547, 4), (553, 8),
  (554, 8), (555, Int.negSucc 3), (557, Int.negSucc 3), (558, Int.negSucc 3), (561, 4), (562, Int.negSucc 5), (563, Int.negSucc 1), (564, 4),
  (568, 10), (569, Int.negSucc 5), (570, 2), (572, 4), (576, 4), (580, Int.negSucc 3), (582, 4), (584, 4),
  (586, 11), (588, 4), (590, 5), (592, Int.negSucc 11), (593, 6), (594, 14), (595, 14), (596, 2),
  (598, Int.negSucc 1), (599, Int.negSucc 1), (600, 8), (601, Int.negSucc 5), (602, Int.negSucc 9), (603, Int.negSucc 9), (608, Int.negSucc 15), (611, Int.negSucc 15)
]

def block3 : SparseRow.Row := [
  (613, Int.negSucc 15), (614, 16), (616, Int.negSucc 15), (617, Int.negSucc 39), (618, 40), (619, Int.negSucc 15), (621, Int.negSucc 15), (622, 16),
  (624, 8), (626, Int.negSucc 11), (628, 8), (630, Int.negSucc 35), (632, Int.negSucc 7), (634, 22), (636, Int.negSucc 7), (638, 42),
  (648, 8), (649, Int.negSucc 0), (650, Int.negSucc 8), (651, 4), (653, 1), (654, 1), (655, Int.negSucc 3), (656, 8),
  (659, 8), (660, 8), (661, 16), (662, Int.negSucc 15), (663, 8), (672, 16), (675, 4), (678, 8),
  (680, Int.negSucc 14), (682, 9), (683, Int.negSucc 3), (684, 7), (686, 15), (688, 2), (689, Int.negSucc 9), (690, Int.negSucc 1),
  (691, 2), (697, Int.negSucc 1), (700, 2), (704, Int.negSucc 31), (705, Int.negSucc 23), (707, Int.negSucc 39), (708, 72), (709, Int.negSucc 31),
  (710, 40), (711, 64), (713, Int.negSucc 15), (714, 40), (715, 8), (716, 24), (717, 16), (718, Int.negSucc 7),
  (719, 16), (720, Int.negSucc 7), (721, Int.negSucc 23), (722, 28), (723, Int.negSucc 11), (724, 16), (725, 32), (726, Int.negSucc 35),
  (727, 20), (728, Int.negSucc 1), (729, Int.negSucc 17), (730, 22), (731, Int.negSucc 5), (732, 2), (733, 18), (734, Int.negSucc 21),
  (735, 6), (739, Int.negSucc 1), (740, 2), (743, Int.negSucc 1), (744, Int.negSucc 3), (747, 6), (755, Int.negSucc 7), (756, 4),
  (757, Int.negSucc 3), (758, 4), (760, 10), (761, Int.negSucc 9), (762, 10), (763, Int.negSucc 7), (764, 4), (765, Int.negSucc 3),
  (766, 4), (768, 22), (769, 6), (770, 4), (771, 4), (772, 6), (773, 22), (774, 4),
  (775, 4), (776, Int.negSucc 19), (777, 4), (778, Int.negSucc 3), (779, Int.negSucc 3), (780, Int.negSucc 7), (781, 16), (782, Int.negSucc 3),
  (783, Int.negSucc 3), (785, Int.negSucc 2), (786, Int.negSucc 0), (787, 4), (789, Int.negSucc 0), (790, Int.negSucc 2), (791, 2), (793, 4),
  (794, 4), (796, 8), (798, Int.negSucc 7), (800, 8), (801, Int.negSucc 7), (802, 32), (803, Int.negSucc 23), (804, 16),
  (805, Int.negSucc 7), (806, 36), (807, Int.negSucc 19), (808, Int.negSucc 3), (811, 4), (812, Int.negSucc 27), (814, Int.negSucc 11), (815, Int.negSucc 7)
]

def block4 : SparseRow.Row := [
  (816, Int.negSucc 7), (818, Int.negSucc 19), (819, Int.negSucc 3), (820, 16), (821, Int.negSucc 23), (822, Int.negSucc 43), (823, Int.negSucc 27), (824, Int.negSucc 1),
  (825, 10), (826, 30), (827, 14), (828, Int.negSucc 21), (829, 30), (830, 50), (831, 34), (836, Int.negSucc 0),
  (837, Int.negSucc 0), (839, 4), (844, 1), (845, Int.negSucc 0), (846, Int.negSucc 1), (847, 4), (852, 8), (854, Int.negSucc 3),
  (855, 4), (856, Int.negSucc 13), (857, 14), (859, Int.negSucc 13), (860, Int.negSucc 7), (862, 4), (863, Int.negSucc 3), (866, 4),
  (867, 4), (868, 4), (869, Int.negSucc 3), (870, Int.negSucc 27), (871, Int.negSucc 3), (873, 10), (874, Int.negSucc 3), (875, 6),
  (876, Int.negSucc 3), (877, 10), (878, 28), (879, 10), (880, Int.negSucc 9), (881, 6), (882, 14), (883, 10),
  (884, Int.negSucc 15), (885, Int.negSucc 7), (886, 10), (887, Int.negSucc 1), (888, 2), (889, Int.negSucc 5), (890, Int.negSucc 5), (891, Int.negSucc 9),
  (892, Int.negSucc 11), (893, Int.negSucc 7), (894, 6), (895, Int.negSucc 1), (897, Int.negSucc 3), (898, Int.negSucc 5), (899, 10), (900, Int.negSucc 15),
  (901, 12), (903, Int.negSucc 7), (904, 14), (905, Int.negSucc 9), (906, 14), (907, Int.negSucc 3), (908, 16), (909, Int.negSucc 11),
  (910, 4), (911, 4), (912, Int.negSucc 11), (913, 20), (915, Int.negSucc 15), (916, 12), (917, Int.negSucc 3), (918, 24),
  (919, 8), (920, 2), (921, Int.negSucc 9), (922, Int.negSucc 9), (923, 6), (924, Int.negSucc 17), (925, 10), (926, Int.negSucc 29),
  (927, Int.negSucc 13), (928, Int.negSucc 3), (930, 4), (932, Int.negSucc 1), (933, 1), (934, 3), (935, Int.negSucc 3), (941, Int.negSucc 0),
  (942, Int.negSucc 0), (943, 4), (945, 4), (946, Int.negSucc 1), (950, Int.negSucc 15), (953, Int.negSucc 3), (958, 8), (960, 8),
  (962, Int.negSucc 13), (964, Int.negSucc 7), (966, 22), (968, Int.negSucc 7), (970, 24), (972, 8), (974, Int.negSucc 15), (977, Int.negSucc 3),
  (979, Int.negSucc 3), (984, Int.negSucc 2), (985, 3), (986, Int.negSucc 1), (987, 4), (988, Int.negSucc 2), (989, Int.negSucc 0), (990, Int.negSucc 1),
  (993, Int.negSucc 7), (994, 8), (997, Int.negSucc 15), (998, 16), (1000, Int.negSucc 7), (1003, Int.negSucc 7), (1004, 8), (1005, 16)
]

def block5 : SparseRow.Row := [
  (1006, Int.negSucc 15), (1007, 8), (1009, Int.negSucc 11), (1010, Int.negSucc 7), (1011, 20), (1012, 16), (1013, Int.negSucc 3), (1014, 20),
  (1016, Int.negSucc 1), (1017, Int.negSucc 3), (1018, Int.negSucc 9), (1019, 12), (1020, 2), (1021, Int.negSucc 3), (1022, 6), (1024, Int.negSucc 3),
  (1025, 4), (1026, 4), (1028, Int.negSucc 3), (1029, 4), (1030, 4), (1031, 4), (1032, 8), (1033, 16),
  (1034, 16), (1035, Int.negSucc 11), (1037, Int.negSucc 3), (1038, Int.negSucc 3), (1040, Int.negSucc 3), (1042, Int.negSucc 1), (1043, 10), (1047, 8),
  (1048, Int.negSucc 3), (1051, 2), (1055, 8), (1057, Int.negSucc 7), (1059, Int.negSucc 4), (1061, 8), (1063, 9), (1065, Int.negSucc 7),
  (1067, 6), (1069, Int.negSucc 7), (1076, 1), (1077, Int.negSucc 5), (1078, Int.negSucc 2), (1079, Int.negSucc 2), (1084, Int.negSucc 0), (1085, Int.negSucc 5),
  (1086, Int.negSucc 0), (1087, Int.negSucc 0), (1092, 16), (1094, Int.negSucc 23), (1095, 8), (1097, Int.negSucc 55), (1099, 56), (1100, Int.negSucc 15),
  (1102, 24), (1103, Int.negSucc 7), (1104, 4), (1105, Int.negSucc 11), (1106, Int.negSucc 7), (1107, 8), (1108, 4), (1109, 4),
  (1110, 16), (1112, 26), (1113, Int.negSucc 33), (1114, 14), (1115, 30), (1116, 14), (1117, Int.negSucc 21), (1118, 2),
  (1119, 18), (1120, 2), (1121, 6), (1124, Int.negSucc 5), (1125, Int.negSucc 5), (1126, 4), (1127, 4), (1128, Int.negSucc 3),
  (1130, 4), (1131, 4), (1132, Int.negSucc 7), (1134, 8), (1135, 8), (1137, Int.negSucc 3), (1138, 8), (1141, 4),
  (1146, Int.negSucc 11), (1150, Int.negSucc 3), (1153, Int.negSucc 7), (1155, 8), (1157, 8), (1159, Int.negSucc 7), (1160, 12), (1161, 20),
  (1162, Int.negSucc 9), (1163, 2), (1164, 8), (1165, 16), (1166, Int.negSucc 9), (1167, 2), (1171, 4), (1175, 4),
  (1176, Int.negSucc 7), (1178, 8), (1179, 4), (1180, 4), (1181, 12), (1182, Int.negSucc 3), (1185, 2), (1186, Int.negSucc 3),
  (1187, Int.negSucc 1), (1188, Int.negSucc 1), (1190, 2), (1191, 4), (1192, Int.negSucc 11), (1193, 10), (1194, Int.negSucc 7), (1195, 2),
  (1196, Int.negSucc 1), (1198, 2), (1200, 12), (1201, Int.negSucc 19), (1203, 16), (1204, 12), (1205, Int.negSucc 19), (1207, 16)
]

def block6 : SparseRow.Row := [
  (1208, Int.negSucc 13), (1209, 6), (1210, Int.negSucc 25), (1211, Int.negSucc 9), (1212, 6), (1213, 2), (1214, 18), (1215, 2),
  (1217, Int.negSucc 3), (1218, Int.negSucc 3), (1219, Int.negSucc 3), (1224, 2), (1225, 6), (1226, 8), (1227, 4), (1228, 2),
  (1229, 2), (1230, 4), (1234, 4), (1238, 8), (1241, 4), (1242, Int.negSucc 7), (1245, Int.negSucc 3), (1248, Int.negSucc 3),
  (1249, 10), (1252, Int.negSucc 3), (1253, 18), (1256, Int.negSucc 3), (1260, Int.negSucc 3), (1261, 4), (1267, Int.negSucc 1), (1271, Int.negSucc 1),
  (1273, Int.negSucc 3), (1274, Int.negSucc 3), (1277, 8), (1278, 8), (1284, 8), (1286, 8), (1289, 8), (1290, Int.negSucc 3),
  (1291, 12), (1292, Int.negSucc 7), (1293, 8), (1294, Int.negSucc 11), (1295, 12), (1297, Int.negSucc 7), (1298, Int.negSucc 19), (1299, Int.negSucc 3),
  (1300, 8), (1301, Int.negSucc 15), (1302, Int.negSucc 19), (1303, Int.negSucc 3), (1304, Int.negSucc 13), (1305, 14), (1306, Int.negSucc 3), (1307, Int.negSucc 3),
  (1308, 2), (1309, Int.negSucc 1), (1312, Int.negSucc 7), (1314, 4), (1318, Int.negSucc 3), (1320, 8), (1321, Int.negSucc 3), (1323, Int.negSucc 3),
  (1325, Int.negSucc 3), (1327, Int.negSucc 3), (1328, 4), (1329, 2), (1331, 2), (1332, 6), (1334, Int.negSucc 1), (1335, 4),
  (1336, 2), (1338, Int.negSucc 13), (1340, Int.negSucc 1), (1342, 14), (1344, 8), (1346, 20), (1347, 4), (1349, Int.negSucc 7),
  (1350, Int.negSucc 27), (1351, Int.negSucc 11), (1352, 10), (1353, Int.negSucc 17), (1354, Int.negSucc 37), (1355, Int.negSucc 21), (1356, 14), (1357, Int.negSucc 21),
  (1358, Int.negSucc 41), (1359, Int.negSucc 25), (1362, 2), (1363, Int.negSucc 1), (1365, 4), (1366, Int.negSucc 1), (1367, 2), (1369, 4),
  (1373, 8), (1377, 8), (1378, Int.negSucc 3), (1379, Int.negSucc 3), (1380, Int.negSucc 7), (1382, 4), (1383, Int.negSucc 3), (1384, 12),
  (1385, Int.negSucc 11), (1387, 12), (1388, 4), (1389, Int.negSucc 3), (1391, 4), (1393, Int.negSucc 15), (1395, 2), (1397, Int.negSucc 15),
  (1399, 10), (1401, Int.negSucc 15), (1403, Int.negSucc 7), (1405, Int.negSucc 15), (1407, Int.negSucc 3), (1417, Int.negSucc 7), (1418, Int.negSucc 7), (1419, 2),
  (1423, Int.negSucc 1), (1424, 8), (1425, Int.negSucc 15), (1426, Int.negSucc 11), (1427, 20), (1428, 8), (1430, Int.negSucc 11), (1431, 4)
]

def block7 : SparseRow.Row := [
  (1440, Int.negSucc 3), (1441, Int.negSucc 5), (1444, 4), (1445, 14), (1448, Int.negSucc 3), (1452, 4), (1456, Int.negSucc 1), (1460, Int.negSucc 1),
  (1463, 4), (1464, Int.negSucc 3), (1467, 4), (1468, Int.negSucc 7), (1471, 8), (1473, Int.negSucc 7), (1474, 4), (1475, Int.negSucc 11),
  (1476, 16), (1477, 8), (1478, 12), (1479, 12), (1480, Int.negSucc 23), (1482, Int.negSucc 23), (1484, Int.negSucc 7), (1486, Int.negSucc 7),
  (1488, 8), (1489, Int.negSucc 11), (1491, 20), (1493, 4), (1494, 4), (1495, Int.negSucc 7), (1496, 2), (1497, 12),
  (1498, 10), (1499, Int.negSucc 19), (1500, 6), (1501, Int.negSucc 3), (1502, 2), (1503, 8), (1504, Int.negSucc 3), (1505, 8),
  (1506, 8), (1507, 12), (1508, Int.negSucc 9), (1509, Int.negSucc 1), (1510, 4), (1511, 4), (1512, 8), (1513, Int.negSucc 3),
  (1514, Int.negSucc 3), (1516, 10), (1517, 6), (1518, Int.negSucc 3), (1522, Int.negSucc 9), (1523, 2), (1524, Int.negSucc 3), (1526, 8),
  (1527, 4), (1530, 4), (1531, 6), (1532, 4), (1534, Int.negSucc 3), (1536, 12), (1537, Int.negSucc 3), (1538, 8),
  (1539, 8), (1540, Int.negSucc 3), (1541, 12), (1542, Int.negSucc 15), (1544, 6), (1545, 22), (1546, Int.negSucc 25), (1547, 10),
  (1548, 10), (1549, 26), (1550, Int.negSucc 29), (1551, 14), (1554, Int.negSucc 1), (1555, 2), (1558, Int.negSucc 1), (1559, 2),
  (1561, Int.negSucc 3), (1565, 8), (1572, 4), (1573, Int.negSucc 3), (1574, 4), (1579, Int.negSucc 7), (1580, Int.negSucc 3), (1581, 4),
  (1582, Int.negSucc 3), (1583, Int.negSucc 7), (1584, Int.negSucc 7), (1585, 16), (1588, 8), (1589, Int.negSucc 15), (1592, 8), (1593, 16),
  (1594, Int.negSucc 9), (1595, Int.negSucc 5), (1596, Int.negSucc 7), (1597, Int.negSucc 15), (1598, Int.negSucc 5), (1599, 14), (1600, 2), (1601, Int.negSucc 1),
  (1603, Int.negSucc 3), (1609, Int.negSucc 1), (1610, Int.negSucc 1), (1611, Int.negSucc 1), (1612, Int.negSucc 0), (1613, Int.negSucc 4), (1615, Int.negSucc 3), (1617, Int.negSucc 7),
  (1621, Int.negSucc 15), (1622, 12), (1623, 12), (1624, Int.negSucc 7), (1625, 4), (1626, 16), (1627, Int.negSucc 19), (1628, 8),
  (1629, Int.negSucc 3), (1631, 4), (1633, Int.negSucc 7), (1635, 8), (1637, Int.negSucc 7), (1638, 8), (1640, Int.negSucc 19), (1641, Int.negSucc 11)
]

def block8 : SparseRow.Row := [
  (1642, Int.negSucc 25), (1643, 18), (1644, 16), (1645, 8), (1646, 14), (1647, Int.negSucc 5), (1650, Int.negSucc 3), (1654, Int.negSucc 3),
  (1656, Int.negSucc 15), (1657, Int.negSucc 3), (1658, Int.negSucc 7), (1659, Int.negSucc 3), (1660, 4), (1662, 4), (1665, Int.negSucc 1), (1666, 4),
  (1667, Int.negSucc 1), (1668, Int.negSucc 1), (1670, 2), (1671, Int.negSucc 3), (1672, 2), (1674, Int.negSucc 1), (1676, Int.negSucc 1), (1678, 2),
  (1681, Int.negSucc 7), (1682, Int.negSucc 11), (1683, 4), (1684, 8), (1685, Int.negSucc 15), (1686, Int.negSucc 3), (1687, 12), (1688, Int.negSucc 9),
  (1689, 2), (1690, Int.negSucc 21), (1691, Int.negSucc 5), (1692, Int.negSucc 5), (1693, Int.negSucc 1), (1694, Int.negSucc 17), (1695, Int.negSucc 1), (1699, Int.negSucc 1),
  (1701, 2), (1702, 2), (1705, 12), (1706, 12), (1707, Int.negSucc 1), (1714, Int.negSucc 11), (1717, 4), (1722, Int.negSucc 5),
  (1725, 4), (1728, Int.negSucc 1), (1729, 13), (1732, Int.negSucc 1), (1733, 13), (1736, Int.negSucc 1), (1740, 2), (1741, Int.negSucc 3),
  (1748, 2), (1749, Int.negSucc 12), (1750, Int.negSucc 10), (1751, Int.negSucc 14), (1756, 2), (1757, Int.negSucc 10), (1758, Int.negSucc 8), (1759, Int.negSucc 12),
  (1765, 16), (1766, Int.negSucc 7), (1767, 24), (1768, Int.negSucc 55), (1770, Int.negSucc 55), (1773, Int.negSucc 15), (1774, 8), (1775, Int.negSucc 23),
  (1777, 13), (1778, 2), (1779, 15), (1781, 29), (1782, Int.negSucc 1), (1783, Int.negSucc 10), (1786, 2), (1787, 26),
  (1789, Int.negSucc 19), (1790, 2), (1791, 20), (1793, Int.negSucc 1), (1794, Int.negSucc 1), (1795, Int.negSucc 1), (1796, Int.negSucc 1), (1797, Int.negSucc 5),
  (1801, Int.negSucc 1), (1802, Int.negSucc 1), (1803, Int.negSucc 1), (1804, Int.negSucc 5), (1805, Int.negSucc 5), (1806, 4), (1808, Int.negSucc 75), (1809, 84),
  (1810, Int.negSucc 75), (1811, Int.negSucc 83), (1812, 84), (1813, 76), (1814, 108), (1815, Int.negSucc 99), (1816, Int.negSucc 27), (1817, 92),
  (1818, Int.negSucc 27), (1819, Int.negSucc 91), (1820, Int.negSucc 67), (1821, Int.negSucc 91), (1822, Int.negSucc 91), (1823, 116), (1824, Int.negSucc 1), (1825, 2),
  (1828, Int.negSucc 1), (1829, Int.negSucc 5), (1832, 2), (1833, Int.negSucc 0), (1836, Int.negSucc 1), (1837, 1), (1840, Int.negSucc 3), (1845, 2),
  (1852, Int.negSucc 1), (1853, Int.negSucc 1), (1857, Int.negSucc 15), (1858, 8), (1859, Int.negSucc 23), (1860, 64), (1862, 64), (1864, 8)
]

def block9 : SparseRow.Row := [
  (1865, 16), (1867, 24), (1868, Int.negSucc 31), (1870, Int.negSucc 31), (1872, Int.negSucc 15), (1874, Int.negSucc 3), (1875, Int.negSucc 3), (1876, 16),
  (1878, 4), (1879, 4), (1880, 14), (1881, Int.negSucc 13), (1882, 4), (1883, 4), (1884, Int.negSucc 29), (1885, 22),
  (1886, Int.negSucc 3), (1887, Int.negSucc 3), (1888, Int.negSucc 2), (1890, 2), (1891, 3), (1892, Int.negSucc 2), (1895, 3), (1896, Int.negSucc 3),
  (1899, 4), (1901, 8), (1903, 8), (1904, 8), (1906, 6), (1907, Int.negSucc 5), (1908, Int.negSucc 7), (1910, 6),
  (1911, Int.negSucc 5), (1912, Int.negSucc 31), (1913, 8), (1914, Int.negSucc 33), (1915, 2), (1917, Int.negSucc 7), (1918, 18), (1919, Int.negSucc 17),
  (1921, Int.negSucc 7), (1922, Int.negSucc 27), (1923, Int.negSucc 11), (1924, Int.negSucc 7), (1926, Int.negSucc 19), (1927, Int.negSucc 3), (1928, 10), (1929, Int.negSucc 17),
  (1930, Int.negSucc 37), (1931, Int.negSucc 21), (1932, 6), (1933, Int.negSucc 13), (1934, Int.negSucc 33), (1935, Int.negSucc 17), (1937, 4), (1938, 4),
  (1939, Int.negSucc 1), (1941, 2), (1942, 2), (1945, Int.negSucc 7), (1946, Int.negSucc 7), (1947, 2), (1953, 8), (1954, Int.negSucc 3),
  (1955, Int.negSucc 3), (1956, 4), (1957, Int.negSucc 3), (1959, 4), (1960, 10), (1961, Int.negSucc 1), (1962, Int.negSucc 3), (1963, 6),
  (1964, 4), (1965, Int.negSucc 3), (1967, 4), (1969, Int.negSucc 15), (1971, 6), (1973, 16), (1975, 2), (1977, Int.negSucc 15),
  (1979, 12), (1981, 16), (1983, Int.negSucc 11), (1984, Int.negSucc 3), (1987, 4), (1992, Int.negSucc 1), (1996, Int.negSucc 5), (1999, 4),
  (2001, 8), (2003, Int.negSucc 7), (2005, 16), (2007, Int.negSucc 15), (2008, 8), (2009, Int.negSucc 15), (2010, Int.negSucc 11), (2011, 20),
  (2012, Int.negSucc 7), (2014, 12), (2015, Int.negSucc 3), (2016, 16), (2017, Int.negSucc 1), (2018, 2), (2019, 2), (2020, 8),
  (2021, Int.negSucc 1), (2022, 2), (2023, 2), (2024, Int.negSucc 14), (2025, 2), (2026, Int.negSucc 1), (2027, Int.negSucc 1), (2028, 15),
  (2029, Int.negSucc 1), (2030, 2), (2031, 2), (2032, Int.negSucc 11), (2033, Int.negSucc 1), (2036, 2), (2041, Int.negSucc 1), (2048, Int.negSucc 47),
  (2051, Int.negSucc 47), (2053, Int.negSucc 15), (2054, 32), (2055, Int.negSucc 15), (2056, Int.negSucc 23), (2059, Int.negSucc 23), (2061, Int.negSucc 15), (2062, 32)
]

def block10 : SparseRow.Row := [
  (2063, Int.negSucc 15), (2064, 6), (2066, Int.negSucc 9), (2067, 4), (2068, Int.negSucc 1), (2070, 18), (2072, Int.negSucc 6), (2074, 1),
  (2075, 4), (2076, 11), (2078, Int.negSucc 8), (2081, 4), (2088, Int.negSucc 1), (2090, 6), (2091, 2), (2093, Int.negSucc 1),
  (2094, Int.negSucc 1), (2095, Int.negSucc 1), (2096, 24), (2097, Int.negSucc 15), (2098, 24), (2099, 16), (2100, 16), (2101, Int.negSucc 7),
  (2102, Int.negSucc 15), (2103, 8), (2104, 72), (2105, Int.negSucc 23), (2106, 32), (2107, 64), (2109, 24), (2111, 8),
  (2112, 20), (2113, 4), (2115, 16), (2116, 4), (2117, Int.negSucc 11), (2118, 16), (2120, Int.negSucc 17), (2121, Int.negSucc 1),
  (2122, Int.negSucc 1), (2123, Int.negSucc 13), (2124, 18), (2125, 2), (2126, 2), (2127, 14), (2137, 2), (2140, Int.negSucc 7),
  (2141, Int.negSucc 1), (2147, Int.negSucc 7), (2148, 8), (2149, Int.negSucc 7), (2150, 8), (2151, Int.negSucc 7), (2160, Int.negSucc 11), (2161, Int.negSucc 11),
  (2162, Int.negSucc 15), (2163, 16), (2164, Int.negSucc 11), (2165, Int.negSucc 11), (2166, Int.negSucc 15), (2167, 16), (2168, Int.negSucc 37), (2169, Int.negSucc 37),
  (2170, Int.negSucc 41), (2171, 42), (2172, 30), (2173, 30), (2174, 34), (2175, Int.negSucc 33), (2184, 2), (2185, 10),
  (2186, 12), (2187, 8), (2188, Int.negSucc 1), (2189, Int.negSucc 1), (2190, Int.negSucc 3), (2193, Int.negSucc 3), (2194, 8), (2197, Int.negSucc 3),
  (2198, 8), (2199, 8), (2208, Int.negSucc 27), (2209, 4), (2210, Int.negSucc 3), (2211, Int.negSucc 3), (2212, Int.negSucc 3), (2213, 4),
  (2214, Int.negSucc 3), (2215, Int.negSucc 3), (2216, 18), (2217, Int.negSucc 3), (2218, 4), (2219, 4), (2220, Int.negSucc 1), (2221, Int.negSucc 3),
  (2222, 4), (2223, 4), (2225, Int.negSucc 0), (2226, Int.negSucc 0), (2227, 4), (2229, Int.negSucc 0), (2230, Int.negSucc 0), (2231, 4),
  (2232, Int.negSucc 3), (2234, 4), (2236, 8), (2238, Int.negSucc 7), (2244, 8), (2247, 8), (2249, Int.negSucc 7), (2250, 16),
  (2251, Int.negSucc 7), (2252, Int.negSucc 7), (2253, Int.negSucc 7), (2254, 16), (2255, Int.negSucc 15), (2257, 8), (2258, Int.negSucc 1), (2259, 6),
  (2262, 2), (2263, Int.negSucc 9), (2265, Int.negSucc 8), (2266, 2), (2267, Int.negSucc 14), (2269, Int.negSucc 6), (2270, 2), (2271, Int.negSucc 16)
]

def block11 : SparseRow.Row := [
  (2272, Int.negSucc 1), (2278, Int.negSucc 1), (2279, 2), (2280, Int.negSucc 1), (2284, 2), (2285, 6), (2288, Int.negSucc 55), (2290, Int.negSucc 31),
  (2291, Int.negSucc 23), (2292, 64), (2293, 8), (2294, 64), (2295, Int.negSucc 7), (2296, 24), (2297, 40), (2299, Int.negSucc 15),
  (2300, 16), (2301, Int.negSucc 39), (2302, 16), (2303, 40)
]

end Binding0

end Brent.Paper2.ActualJacobianKernel
