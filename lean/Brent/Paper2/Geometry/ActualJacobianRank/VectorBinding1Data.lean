import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding1

def block0 : SparseRow.Row := [
  (0, Int.negSucc 11), (1, 4), (2, Int.negSucc 5), (3, Int.negSucc 9), (4, 4), (5, Int.negSucc 11), (6, Int.negSucc 21), (7, Int.negSucc 25),
  (9, 8), (10, 18), (11, 22), (12, Int.negSucc 19), (13, 12), (14, 2), (15, Int.negSucc 1), (16, Int.negSucc 3),
  (24, 4), (25, Int.negSucc 1), (29, Int.negSucc 1), (32, Int.negSucc 3), (33, 4), (35, Int.negSucc 3), (36, Int.negSucc 7), (37, 8),
  (39, Int.negSucc 7), (41, Int.negSucc 7), (42, 4), (43, 4), (44, 8), (46, Int.negSucc 3), (47, 4), (48, Int.negSucc 31),
  (49, 4), (50, Int.negSucc 3), (51, Int.negSucc 3), (52, 24), (53, Int.negSucc 3), (54, 4), (55, 4), (56, 12),
  (57, Int.negSucc 3), (58, 4), (59, 4), (60, Int.negSucc 39), (61, 4), (62, Int.negSucc 3), (63, Int.negSucc 3), (64, Int.negSucc 7),
  (65, Int.negSucc 9), (66, Int.negSucc 1), (67, Int.negSucc 3), (68, 8), (69, 6), (70, 2), (73, Int.negSucc 3), (75, Int.negSucc 3),
  (77, Int.negSucc 7), (79, Int.negSucc 7), (81, 8), (82, Int.negSucc 15), (83, 8), (84, 16), (85, Int.negSucc 7), (86, 16),
  (87, 8), (88, Int.negSucc 23), (91, Int.negSucc 23), (92, Int.negSucc 7), (95, Int.negSucc 7), (96, Int.negSucc 3), (98, 7), (99, 5),
  (100, 4), (102, Int.negSucc 10), (103, Int.negSucc 4), (104, 4), (106, Int.negSucc 20), (107, Int.negSucc 4), (108, 4), (110, Int.negSucc 22),
  (111, Int.negSucc 4), (114, Int.negSucc 1), (115, 2), (117, 2), (121, 7), (122, Int.negSucc 1), (123, 2), (129, Int.negSucc 47),
  (130, 48), (132, 16), (135, 16), (137, 16), (138, Int.negSucc 15), (140, 16), (143, 16), (144, Int.negSucc 7),
  (145, 16), (147, 20), (148, Int.negSucc 7), (149, 16), (150, 16), (151, 4), (152, 8), (153, 16),
  (154, Int.negSucc 19), (155, 20), (156, 8), (157, 16), (158, Int.negSucc 31), (159, 8), (160, Int.negSucc 1), (161, Int.negSucc 1),
  (168, 3), (169, 1), (170, Int.negSucc 3), (171, Int.negSucc 3), (172, Int.negSucc 9), (173, Int.negSucc 7), (175, 2), (176, Int.negSucc 7),
  (177, Int.negSucc 27), (178, 30), (179, Int.negSucc 1), (180, Int.negSucc 7), (181, Int.negSucc 27), (182, 34), (183, Int.negSucc 5), (186, 34)
]

def block1 : SparseRow.Row := [
  (187, Int.negSucc 41), (190, 2), (191, Int.negSucc 9), (192, 16), (193, 16), (194, 22), (195, Int.negSucc 21), (196, Int.negSucc 7),
  (197, Int.negSucc 7), (198, Int.negSucc 13), (199, 14), (200, 28), (201, 28), (202, 34), (203, Int.negSucc 33), (204, 16),
  (205, 16), (206, 22), (207, Int.negSucc 21), (209, Int.negSucc 5), (210, Int.negSucc 1), (211, Int.negSucc 1), (213, Int.negSucc 5), (214, Int.negSucc 1),
  (215, Int.negSucc 1), (216, 4), (218, Int.negSucc 3), (219, Int.negSucc 3), (220, Int.negSucc 7), (222, 8), (223, 8), (231, 4),
  (233, Int.negSucc 3), (234, 8), (237, Int.negSucc 3), (238, 8), (239, Int.negSucc 23), (240, 8), (241, Int.negSucc 7), (242, 2),
  (243, 14), (245, 16), (246, Int.negSucc 9), (247, Int.negSucc 5), (248, 12), (249, 28), (250, Int.negSucc 21), (251, 6),
  (252, 16), (254, Int.negSucc 5), (255, 22), (260, Int.negSucc 7), (261, Int.negSucc 7), (262, Int.negSucc 1), (263, Int.negSucc 1), (265, 5),
  (267, 5), (268, Int.negSucc 7), (269, Int.negSucc 5), (270, Int.negSucc 1), (279, Int.negSucc 7), (280, Int.negSucc 23), (281, 24), (282, Int.negSucc 23),
  (287, 8), (289, 8), (291, Int.negSucc 3), (293, Int.negSucc 7), (297, Int.negSucc 7), (299, Int.negSucc 9), (301, Int.negSucc 7), (303, Int.negSucc 11),
  (305, 4), (310, Int.negSucc 1), (311, 2), (313, Int.negSucc 4), (317, 2), (318, 2), (319, Int.negSucc 1), (320, 16),
  (321, Int.negSucc 47), (322, Int.negSucc 63), (323, 96), (325, Int.negSucc 63), (327, 64), (328, Int.negSucc 15), (330, 64), (331, Int.negSucc 47),
  (333, 32), (335, Int.negSucc 31), (336, Int.negSucc 9), (337, Int.negSucc 9), (338, Int.negSucc 3), (339, 4), (340, 18), (341, 18),
  (342, 12), (343, Int.negSucc 11), (344, Int.negSucc 13), (345, Int.negSucc 13), (346, Int.negSucc 7), (347, 8), (348, Int.negSucc 5), (349, Int.negSucc 5),
  (350, Int.negSucc 11), (351, 12), (352, Int.negSucc 6), (355, 5), (356, 2), (359, Int.negSucc 1), (363, Int.negSucc 1), (371, Int.negSucc 11),
  (373, Int.negSucc 3), (374, 8), (379, 4), (381, Int.negSucc 3), (382, 8), (385, 8), (386, 2), (387, 6),
  (389, Int.negSucc 7), (390, Int.negSucc 1), (391, Int.negSucc 5), (394, Int.negSucc 27), (395, Int.negSucc 27), (398, Int.negSucc 23), (399, Int.negSucc 23), (401, Int.negSucc 7)
]

def block2 : SparseRow.Row := [
  (403, 4), (407, Int.negSucc 3), (409, Int.negSucc 7), (411, Int.negSucc 3), (413, Int.negSucc 15), (415, Int.negSucc 3), (417, 2), (418, Int.negSucc 11),
  (419, Int.negSucc 1), (420, 2), (421, Int.negSucc 3), (422, 14), (423, 4), (424, 22), (425, Int.negSucc 15), (426, 10),
  (427, 20), (428, 2), (429, 4), (430, Int.negSucc 1), (433, Int.negSucc 1), (434, 2), (435, 2), (437, Int.negSucc 1),
  (438, 2), (439, 2), (440, Int.negSucc 17), (441, Int.negSucc 1), (442, 2), (443, 2), (444, 4), (445, 2),
  (446, Int.negSucc 1), (447, Int.negSucc 1), (448, 2), (449, 6), (450, 8), (451, 4), (453, 2), (454, 2),
  (455, 2), (456, Int.negSucc 1), (457, Int.negSucc 4), (458, Int.negSucc 6), (459, Int.negSucc 2), (465, Int.negSucc 15), (466, 32), (467, Int.negSucc 15),
  (468, 16), (471, 16), (472, 80), (473, Int.negSucc 15), (474, 32), (475, 64), (476, 16), (479, 16),
  (480, 4), (481, 4), (482, Int.negSucc 1), (483, 2), (484, Int.negSucc 11), (485, Int.negSucc 11), (486, Int.negSucc 5), (487, 6),
  (488, Int.negSucc 23), (489, Int.negSucc 23), (490, Int.negSucc 17), (491, 18), (492, Int.negSucc 3), (493, Int.negSucc 3), (494, Int.negSucc 9), (495, 10),
  (497, 4), (499, 4), (500, Int.negSucc 7), (501, Int.negSucc 5), (502, Int.negSucc 1), (505, Int.negSucc 4), (507, Int.negSucc 4), (508, 8),
  (509, 8), (510, 2), (511, 2), (513, 4), (514, Int.negSucc 7), (519, 16), (521, Int.negSucc 3), (522, 8),
  (523, 12), (527, Int.negSucc 7), (529, Int.negSucc 11), (530, 4), (531, Int.negSucc 7), (533, 12), (534, Int.negSucc 13), (535, 2),
  (536, 8), (537, Int.negSucc 23), (538, Int.negSucc 3), (539, Int.negSucc 19), (541, Int.negSucc 11), (542, Int.negSucc 13), (543, Int.negSucc 21), (547, 4),
  (553, Int.negSucc 1), (554, Int.negSucc 1), (555, Int.negSucc 3), (557, Int.negSucc 3), (558, Int.negSucc 3), (561, 4), (562, Int.negSucc 5), (563, Int.negSucc 1),
  (564, 4), (568, 20), (569, Int.negSucc 15), (570, 12), (572, 4), (576, 4), (579, Int.negSucc 4), (580, Int.negSucc 3),
  (582, 4), (583, 5), (584, 4), (586, 6), (587, Int.negSucc 4), (588, 4), (591, Int.negSucc 4), (592, Int.negSucc 6)
]

def block3 : SparseRow.Row := [
  (593, 6), (594, 9), (595, 9), (596, 2), (598, Int.negSucc 1), (599, Int.negSucc 1), (600, 8), (601, Int.negSucc 5),
  (602, Int.negSucc 9), (603, Int.negSucc 9), (608, Int.negSucc 15), (611, Int.negSucc 15), (613, Int.negSucc 15), (614, 16), (616, Int.negSucc 15), (617, Int.negSucc 79),
  (618, 80), (619, Int.negSucc 15), (621, Int.negSucc 15), (622, 16), (624, 8), (626, Int.negSucc 1), (627, Int.negSucc 9), (628, 8),
  (630, Int.negSucc 25), (631, Int.negSucc 9), (632, Int.negSucc 7), (634, 22), (635, 10), (636, Int.negSucc 7), (638, 42), (639, 10),
  (648, Int.negSucc 1), (649, Int.negSucc 5), (650, Int.negSucc 3), (651, 4), (653, 6), (654, 6), (655, Int.negSucc 3), (656, 8),
  (659, 8), (660, 8), (661, 16), (662, Int.negSucc 15), (663, 8), (672, 11), (675, Int.negSucc 0), (676, Int.negSucc 4),
  (678, 8), (679, 5), (680, Int.negSucc 4), (682, 14), (683, 1), (684, 7), (686, 20), (687, 5),
  (688, 2), (689, Int.negSucc 4), (690, Int.negSucc 1), (691, 2), (697, Int.negSucc 1), (700, 2), (704, Int.negSucc 31), (705, Int.negSucc 23),
  (707, Int.negSucc 39), (708, 72), (709, Int.negSucc 31), (710, 40), (711, 64), (712, 40), (713, Int.negSucc 15), (714, 40),
  (715, 48), (716, 24), (717, 16), (718, Int.negSucc 7), (719, 16), (720, Int.negSucc 7), (721, Int.negSucc 23), (722, 18),
  (723, Int.negSucc 1), (724, 16), (725, 32), (726, Int.negSucc 25), (727, 10), (728, Int.negSucc 11), (729, Int.negSucc 27), (730, 22),
  (731, Int.negSucc 5), (732, Int.negSucc 7), (733, 8), (734, Int.negSucc 1), (735, Int.negSucc 13), (739, Int.negSucc 1), (740, 2), (743, Int.negSucc 1),
  (744, 1), (747, 1), (755, Int.negSucc 7), (756, 4), (757, Int.negSucc 3), (758, 4), (760, 20), (761, Int.negSucc 19),
  (762, 20), (763, Int.negSucc 7), (764, 4), (765, Int.negSucc 3), (766, 4), (768, 32), (769, 16), (770, 4),
  (771, 4), (772, 16), (773, 32), (774, 4), (775, 4), (776, Int.negSucc 19), (777, 4), (778, Int.negSucc 3),
  (779, Int.negSucc 3), (780, Int.negSucc 7), (781, 16), (782, Int.negSucc 3), (783, Int.negSucc 3), (785, Int.negSucc 7), (786, Int.negSucc 5), (787, 4)
]

def block4 : SparseRow.Row := [
  (789, Int.negSucc 5), (790, Int.negSucc 7), (791, 2), (793, 4), (794, 4), (796, 8), (798, Int.negSucc 7), (800, 8),
  (801, Int.negSucc 7), (802, 52), (803, Int.negSucc 43), (804, 16), (805, Int.negSucc 7), (806, 56), (807, Int.negSucc 39), (808, 16),
  (811, 24), (812, Int.negSucc 47), (814, Int.negSucc 31), (815, Int.negSucc 7), (816, Int.negSucc 7), (818, Int.negSucc 9), (819, Int.negSucc 13), (820, 16),
  (821, Int.negSucc 23), (822, Int.negSucc 33), (823, Int.negSucc 37), (824, Int.negSucc 11), (825, 20), (826, 30), (827, 34), (828, Int.negSucc 31),
  (829, 40), (830, 50), (831, 54), (836, Int.negSucc 5), (837, Int.negSucc 5), (839, 4), (840, 5), (842, Int.negSucc 4),
  (844, Int.negSucc 3), (845, Int.negSucc 5), (846, Int.negSucc 1), (847, 4), (852, 8), (854, Int.negSucc 3), (855, 4), (856, Int.negSucc 23),
  (857, 24), (859, Int.negSucc 23), (860, Int.negSucc 7), (862, 4), (863, Int.negSucc 3), (866, 4), (867, 4), (868, 4),
  (869, Int.negSucc 3), (870, Int.negSucc 17), (871, Int.negSucc 13), (873, 20), (874, Int.negSucc 3), (875, 16), (876, Int.negSucc 3), (877, 20),
  (878, 18), (879, 30), (880, Int.negSucc 9), (881, 6), (882, 14), (883, 10), (884, Int.negSucc 25), (885, Int.negSucc 17),
  (886, 10), (887, Int.negSucc 1), (888, 12), (889, Int.negSucc 5), (890, Int.negSucc 15), (891, Int.negSucc 9), (892, Int.negSucc 21), (893, Int.negSucc 17),
  (894, 6), (895, Int.negSucc 1), (897, Int.negSucc 3), (898, Int.negSucc 5), (899, 10), (900, Int.negSucc 15), (901, 12), (903, Int.negSucc 7),
  (904, 24), (905, Int.negSucc 19), (906, 24), (907, Int.negSucc 3), (908, 16), (909, Int.negSucc 11), (910, 4), (911, 4),
  (912, Int.negSucc 11), (913, 20), (914, Int.negSucc 9), (915, Int.negSucc 5), (916, 12), (917, Int.negSucc 3), (918, 14), (919, 18),
  (920, Int.negSucc 7), (922, Int.negSucc 9), (923, Int.negSucc 13), (924, Int.negSucc 27), (925, 20), (926, Int.negSucc 29), (927, Int.negSucc 33), (928, Int.negSucc 3),
  (930, 4), (932, Int.negSucc 1), (933, 6), (934, 8), (935, Int.negSucc 3), (936, 5), (938, Int.negSucc 4), (941, Int.negSucc 5),
  (942, Int.negSucc 5), (943, 4), (945, 4), (946, Int.negSucc 11), (950, Int.negSucc 15), (953, Int.negSucc 3), (958, 8), (960, 8)
]

def block5 : SparseRow.Row := [
  (962, 6), (963, Int.negSucc 9), (964, Int.negSucc 7), (966, 2), (967, 10), (968, Int.negSucc 7), (970, 14), (971, 10),
  (972, 8), (974, 14), (975, Int.negSucc 9), (977, Int.negSucc 3), (979, Int.negSucc 3), (984, Int.negSucc 7), (985, Int.negSucc 1), (986, Int.negSucc 1),
  (987, 4), (988, Int.negSucc 7), (989, Int.negSucc 5), (990, Int.negSucc 1), (993, Int.negSucc 7), (994, 8), (997, Int.negSucc 15), (998, 16),
  (1000, Int.negSucc 7), (1003, Int.negSucc 7), (1004, 8), (1005, 16), (1006, Int.negSucc 15), (1007, 8), (1009, Int.negSucc 11), (1010, 2),
  (1011, 10), (1012, 16), (1013, Int.negSucc 3), (1014, 20), (1016, Int.negSucc 11), (1017, Int.negSucc 3), (1018, Int.negSucc 9), (1019, 2),
  (1020, Int.negSucc 7), (1021, Int.negSucc 3), (1022, Int.negSucc 3), (1024, Int.negSucc 3), (1025, 4), (1026, 4), (1028, Int.negSucc 3), (1029, 4),
  (1030, 4), (1031, 4), (1032, 8), (1033, 6), (1034, 6), (1035, Int.negSucc 11), (1037, Int.negSucc 3), (1038, Int.negSucc 3),
  (1040, Int.negSucc 3), (1042, Int.negSucc 1), (1043, 10), (1047, 8), (1048, Int.negSucc 3), (1051, Int.negSucc 7), (1055, 8), (1057, Int.negSucc 7),
  (1061, 8), (1063, 4), (1065, Int.negSucc 7), (1067, 6), (1069, Int.negSucc 7), (1076, 6), (1077, Int.negSucc 5), (1078, Int.negSucc 7),
  (1079, Int.negSucc 7), (1080, Int.negSucc 4), (1082, 5), (1083, 5), (1084, 4), (1085, Int.negSucc 5), (1086, Int.negSucc 5), (1087, Int.negSucc 5),
  (1092, 16), (1094, Int.negSucc 63), (1095, 48), (1097, Int.negSucc 95), (1099, 96), (1100, Int.negSucc 15), (1102, 64), (1103, Int.negSucc 47),
  (1104, 4), (1105, Int.negSucc 11), (1106, 2), (1107, Int.negSucc 1), (1108, 4), (1109, 4), (1110, 6), (1111, 10),
  (1112, 16), (1113, Int.negSucc 23), (1114, 14), (1115, 10), (1116, 4), (1117, Int.negSucc 11), (1118, 2), (1119, Int.negSucc 1),
  (1120, 2), (1121, 6), (1124, Int.negSucc 5), (1125, Int.negSucc 5), (1126, 4), (1127, 4), (1128, Int.negSucc 3), (1130, 4),
  (1131, 4), (1132, Int.negSucc 7), (1134, 8), (1135, 8), (1137, Int.negSucc 3), (1138, 8), (1141, 4), (1146, Int.negSucc 11),
  (1150, Int.negSucc 3), (1153, Int.negSucc 7), (1155, 8), (1157, 8), (1159, Int.negSucc 7), (1160, 12), (1161, 20), (1162, Int.negSucc 9)
]

def block6 : SparseRow.Row := [
  (1163, 2), (1164, 8), (1165, 16), (1166, Int.negSucc 9), (1167, 2), (1171, 4), (1175, 4), (1176, 2),
  (1177, Int.negSucc 9), (1178, Int.negSucc 1), (1179, Int.negSucc 5), (1180, 4), (1181, 12), (1182, Int.negSucc 3), (1185, 2), (1186, Int.negSucc 3),
  (1187, Int.negSucc 1), (1188, Int.negSucc 1), (1190, 2), (1191, 4), (1192, Int.negSucc 21), (1193, 20), (1194, Int.negSucc 17), (1195, 12),
  (1196, Int.negSucc 1), (1198, 2), (1200, 12), (1201, Int.negSucc 19), (1202, 10), (1203, 6), (1204, 12), (1205, Int.negSucc 19),
  (1206, 10), (1207, 6), (1208, Int.negSucc 23), (1209, 16), (1210, Int.negSucc 25), (1211, Int.negSucc 29), (1212, Int.negSucc 3), (1213, 12),
  (1214, Int.negSucc 1), (1215, 2), (1217, Int.negSucc 3), (1218, Int.negSucc 3), (1219, Int.negSucc 3), (1224, 2), (1225, 6), (1226, 8),
  (1227, 4), (1228, 2), (1229, 2), (1230, 4), (1234, 4), (1238, 8), (1241, 4), (1242, Int.negSucc 7),
  (1245, Int.negSucc 3), (1248, Int.negSucc 3), (1249, 40), (1252, Int.negSucc 3), (1253, 48), (1256, Int.negSucc 3), (1257, 20), (1260, Int.negSucc 3),
  (1261, 24), (1267, Int.negSucc 1), (1271, Int.negSucc 1), (1273, Int.negSucc 3), (1274, Int.negSucc 3), (1277, 8), (1278, 8), (1284, 8),
  (1286, 8), (1289, 8), (1290, Int.negSucc 23), (1291, 32), (1292, Int.negSucc 47), (1293, 8), (1294, Int.negSucc 71), (1295, 32),
  (1297, Int.negSucc 7), (1298, Int.negSucc 9), (1299, Int.negSucc 13), (1300, 8), (1301, Int.negSucc 15), (1302, Int.negSucc 9), (1303, Int.negSucc 13), (1304, Int.negSucc 23),
  (1305, 24), (1306, Int.negSucc 3), (1307, Int.negSucc 3), (1308, Int.negSucc 7), (1309, 8), (1312, Int.negSucc 7), (1314, 4), (1318, Int.negSucc 3),
  (1320, 8), (1321, Int.negSucc 3), (1323, Int.negSucc 3), (1325, Int.negSucc 3), (1327, Int.negSucc 3), (1328, 4), (1329, 2), (1331, 2),
  (1332, 6), (1334, Int.negSucc 1), (1335, 4), (1336, 2), (1338, Int.negSucc 13), (1340, Int.negSucc 1), (1342, 14), (1344, 8),
  (1346, 10), (1347, 14), (1349, Int.negSucc 7), (1350, Int.negSucc 17), (1351, Int.negSucc 21), (1352, 20), (1353, Int.negSucc 27), (1354, Int.negSucc 37),
  (1355, Int.negSucc 41), (1356, 24), (1357, Int.negSucc 31), (1358, Int.negSucc 41), (1359, Int.negSucc 45), (1362, 2), (1363, Int.negSucc 1), (1365, 4)
]

def block7 : SparseRow.Row := [
  (1366, Int.negSucc 1), (1367, 2), (1369, 4), (1373, 8), (1377, 8), (1378, Int.negSucc 3), (1379, Int.negSucc 3), (1380, Int.negSucc 7),
  (1382, 4), (1383, Int.negSucc 3), (1384, 12), (1385, Int.negSucc 11), (1387, 12), (1388, 4), (1389, Int.negSucc 3), (1391, 4),
  (1393, Int.negSucc 15), (1395, 12), (1397, Int.negSucc 15), (1399, 20), (1401, Int.negSucc 15), (1403, Int.negSucc 7), (1405, Int.negSucc 15), (1407, Int.negSucc 3),
  (1417, 2), (1418, 2), (1419, 2), (1423, Int.negSucc 1), (1424, 8), (1425, Int.negSucc 15), (1426, Int.negSucc 31), (1427, 40),
  (1428, 8), (1430, Int.negSucc 31), (1431, 24), (1440, Int.negSucc 3), (1441, 4), (1444, 4), (1445, 4), (1448, Int.negSucc 3),
  (1452, 4), (1453, Int.negSucc 19), (1456, Int.negSucc 1), (1460, Int.negSucc 1), (1463, 4), (1464, Int.negSucc 3), (1467, 4), (1468, Int.negSucc 7),
  (1471, 8), (1473, Int.negSucc 7), (1474, 24), (1475, Int.negSucc 31), (1476, 16), (1477, 8), (1478, Int.negSucc 7), (1479, 32),
  (1480, Int.negSucc 23), (1482, Int.negSucc 23), (1484, Int.negSucc 7), (1486, Int.negSucc 7), (1488, 8), (1489, Int.negSucc 11), (1490, 10), (1491, 10),
  (1493, 4), (1494, 4), (1495, Int.negSucc 7), (1496, 12), (1497, 12), (1498, 10), (1499, Int.negSucc 9), (1500, 16),
  (1501, Int.negSucc 3), (1502, 12), (1503, 8), (1504, Int.negSucc 3), (1505, 8), (1506, 8), (1507, 12), (1508, Int.negSucc 19),
  (1509, Int.negSucc 11), (1510, 4), (1511, 4), (1512, Int.negSucc 1), (1513, Int.negSucc 3), (1514, 6), (1516, 20), (1517, 16),
  (1518, Int.negSucc 3), (1522, Int.negSucc 9), (1523, 2), (1524, Int.negSucc 3), (1526, 8), (1527, 4), (1530, 4), (1531, 16),
  (1532, 4), (1534, Int.negSucc 3), (1536, 32), (1537, 16), (1538, Int.negSucc 21), (1539, 38), (1540, Int.negSucc 23), (1541, Int.negSucc 7),
  (1542, 14), (1543, Int.negSucc 29), (1544, Int.negSucc 3), (1545, 12), (1546, Int.negSucc 5), (1547, Int.negSucc 9), (1549, 16), (1550, Int.negSucc 9),
  (1551, Int.negSucc 5), (1554, Int.negSucc 1), (1555, 2), (1558, Int.negSucc 1), (1559, 2), (1561, Int.negSucc 3), (1565, 8), (1572, 4),
  (1573, Int.negSucc 3), (1574, 4), (1579, Int.negSucc 7), (1580, Int.negSucc 23), (1581, 24), (1582, Int.negSucc 23), (1583, Int.negSucc 7), (1584, Int.negSucc 7)
]

def block8 : SparseRow.Row := [
  (1585, 16), (1586, Int.negSucc 19), (1588, 8), (1589, Int.negSucc 15), (1590, 20), (1592, 8), (1593, 16), (1595, Int.negSucc 15),
  (1596, Int.negSucc 7), (1597, Int.negSucc 15), (1598, Int.negSucc 35), (1599, 44), (1600, 2), (1601, Int.negSucc 1), (1603, Int.negSucc 3), (1609, 3),
  (1610, Int.negSucc 1), (1611, 3), (1612, Int.negSucc 5), (1613, Int.negSucc 4), (1615, 1), (1617, Int.negSucc 7), (1618, Int.negSucc 19), (1619, 20),
  (1621, Int.negSucc 15), (1622, 32), (1623, Int.negSucc 7), (1624, Int.negSucc 7), (1625, 24), (1626, 16), (1627, Int.negSucc 39), (1628, 8),
  (1629, Int.negSucc 23), (1631, 24), (1633, Int.negSucc 7), (1635, 8), (1637, Int.negSucc 7), (1638, 8), (1640, Int.negSucc 19), (1641, Int.negSucc 11),
  (1642, Int.negSucc 25), (1643, 18), (1644, 16), (1645, 8), (1646, Int.negSucc 5), (1647, 14), (1650, Int.negSucc 3), (1654, Int.negSucc 3),
  (1656, Int.negSucc 5), (1657, 6), (1658, 2), (1659, 6), (1660, 4), (1662, 4), (1665, Int.negSucc 1), (1666, 4),
  (1667, Int.negSucc 1), (1668, Int.negSucc 1), (1670, 2), (1671, Int.negSucc 3), (1672, 2), (1674, Int.negSucc 1), (1676, Int.negSucc 1), (1678, 2),
  (1681, Int.negSucc 7), (1682, Int.negSucc 1), (1683, Int.negSucc 5), (1684, 8), (1685, Int.negSucc 15), (1686, 6), (1687, 2), (1688, Int.negSucc 19),
  (1689, 12), (1690, Int.negSucc 21), (1691, Int.negSucc 25), (1692, Int.negSucc 15), (1693, 8), (1694, Int.negSucc 17), (1695, Int.negSucc 21), (1699, Int.negSucc 1),
  (1701, 2), (1702, 2), (1705, 7), (1706, 7), (1707, Int.negSucc 1), (1714, Int.negSucc 11), (1717, 4), (1722, 4),
  (1725, 4), (1728, Int.negSucc 1), (1729, 18), (1732, Int.negSucc 1), (1733, 18), (1736, Int.negSucc 1), (1740, 2), (1741, Int.negSucc 13),
  (1748, 2), (1749, Int.negSucc 17), (1750, Int.negSucc 15), (1751, Int.negSucc 19), (1753, 5), (1754, 5), (1755, 5), (1756, 2),
  (1757, Int.negSucc 15), (1758, Int.negSucc 13), (1759, Int.negSucc 17), (1765, 16), (1766, Int.negSucc 47), (1767, 64), (1768, Int.negSucc 95), (1770, Int.negSucc 95),
  (1773, Int.negSucc 15), (1774, 48), (1775, Int.negSucc 63), (1777, 18), (1778, 2), (1779, 20), (1781, 34), (1782, Int.negSucc 1),
  (1783, Int.negSucc 15), (1786, 2), (1787, 26), (1789, Int.negSucc 29), (1790, 2), (1791, 20), (1793, Int.negSucc 1), (1794, Int.negSucc 1)
]

def block9 : SparseRow.Row := [
  (1795, Int.negSucc 1), (1796, Int.negSucc 1), (1797, Int.negSucc 5), (1801, 3), (1802, 3), (1803, 3), (1804, Int.negSucc 5), (1805, Int.negSucc 5),
  (1806, 4), (1808, Int.negSucc 95), (1809, 104), (1810, Int.negSucc 95), (1811, Int.negSucc 103), (1812, 104), (1813, 96), (1814, 168),
  (1815, Int.negSucc 159), (1816, Int.negSucc 7), (1817, 112), (1818, Int.negSucc 7), (1819, Int.negSucc 111), (1820, Int.negSucc 87), (1821, Int.negSucc 111), (1822, Int.negSucc 151),
  (1823, 176), (1824, Int.negSucc 1), (1825, 2), (1828, Int.negSucc 1), (1829, Int.negSucc 5), (1832, 2), (1833, 4), (1836, Int.negSucc 1),
  (1837, 6), (1840, Int.negSucc 3), (1845, 2), (1848, 5), (1852, Int.negSucc 1), (1853, Int.negSucc 1), (1857, Int.negSucc 15), (1858, 48),
  (1859, Int.negSucc 63), (1860, 64), (1862, 64), (1864, 48), (1865, 16), (1867, 64), (1868, Int.negSucc 31), (1870, Int.negSucc 31),
  (1872, Int.negSucc 15), (1874, Int.negSucc 3), (1875, Int.negSucc 3), (1876, 16), (1878, 4), (1879, 4), (1880, 4), (1881, Int.negSucc 3),
  (1882, 4), (1883, 4), (1884, Int.negSucc 39), (1885, 32), (1886, Int.negSucc 3), (1887, Int.negSucc 3), (1888, 2), (1890, 2),
  (1891, Int.negSucc 1), (1892, Int.negSucc 7), (1895, 8), (1896, Int.negSucc 3), (1899, 4), (1901, 8), (1903, 8), (1904, 8),
  (1906, 16), (1907, Int.negSucc 15), (1908, Int.negSucc 7), (1910, Int.negSucc 3), (1911, 4), (1912, Int.negSucc 31), (1913, 8), (1914, Int.negSucc 43),
  (1915, 12), (1917, Int.negSucc 7), (1918, 28), (1919, Int.negSucc 27), (1921, Int.negSucc 7), (1922, Int.negSucc 17), (1923, Int.negSucc 21), (1924, Int.negSucc 7),
  (1926, Int.negSucc 9), (1927, Int.negSucc 13), (1928, 20), (1929, Int.negSucc 27), (1930, Int.negSucc 37), (1931, Int.negSucc 41), (1932, 16), (1933, Int.negSucc 23),
  (1934, Int.negSucc 33), (1935, Int.negSucc 37), (1937, 4), (1938, 4), (1939, Int.negSucc 1), (1941, 2), (1942, 2), (1945, Int.negSucc 2),
  (1946, Int.negSucc 2), (1947, 2), (1953, 8), (1954, Int.negSucc 3), (1955, Int.negSucc 3), (1956, 4), (1957, Int.negSucc 3), (1959, 4),
  (1960, 20), (1961, Int.negSucc 11), (1962, Int.negSucc 3), (1963, 16), (1964, 4), (1965, Int.negSucc 3), (1967, 4), (1969, Int.negSucc 15),
  (1971, 16), (1973, 16), (1975, Int.negSucc 7), (1977, Int.negSucc 15), (1979, 12), (1981, 16), (1983, Int.negSucc 31), (1984, Int.negSucc 3)
]

def block10 : SparseRow.Row := [
  (1987, 4), (1992, Int.negSucc 1), (1996, Int.negSucc 5), (1999, 4), (2001, 8), (2003, Int.negSucc 7), (2005, 16), (2007, Int.negSucc 15),
  (2008, 8), (2009, Int.negSucc 15), (2010, Int.negSucc 31), (2011, 40), (2012, Int.negSucc 7), (2014, 32), (2015, Int.negSucc 23), (2016, 11),
  (2017, Int.negSucc 1), (2018, 2), (2019, 2), (2020, 3), (2021, Int.negSucc 1), (2022, 2), (2023, 2), (2024, Int.negSucc 4),
  (2025, 2), (2026, Int.negSucc 1), (2027, Int.negSucc 1), (2028, 15), (2029, Int.negSucc 1), (2030, 2), (2031, 2), (2032, Int.negSucc 6),
  (2033, Int.negSucc 1), (2036, 2), (2041, Int.negSucc 1), (2048, Int.negSucc 47), (2051, Int.negSucc 47), (2053, Int.negSucc 15), (2054, 32), (2055, Int.negSucc 15),
  (2056, 16), (2059, 16), (2061, Int.negSucc 15), (2062, 32), (2063, Int.negSucc 15), (2064, 6), (2066, Int.negSucc 4), (2067, Int.negSucc 0),
  (2068, Int.negSucc 1), (2070, 13), (2071, 5), (2072, Int.negSucc 11), (2074, 1), (2075, Int.negSucc 0), (2076, 6), (2078, Int.negSucc 8),
  (2079, Int.negSucc 4), (2081, 4), (2088, Int.negSucc 1), (2089, Int.negSucc 4), (2090, 1), (2091, Int.negSucc 2), (2093, Int.negSucc 1), (2094, Int.negSucc 1),
  (2095, Int.negSucc 1), (2096, 24), (2097, Int.negSucc 15), (2098, 24), (2099, 16), (2100, 16), (2101, Int.negSucc 7), (2102, Int.negSucc 15),
  (2103, 8), (2104, 112), (2105, Int.negSucc 23), (2106, 32), (2107, 104), (2109, 24), (2111, 8), (2113, Int.negSucc 15),
  (2114, 10), (2115, 6), (2116, Int.negSucc 15), (2117, Int.negSucc 31), (2118, 26), (2119, Int.negSucc 9), (2120, 12), (2121, 28),
  (2122, Int.negSucc 21), (2123, 6), (2124, 8), (2125, Int.negSucc 7), (2126, 2), (2127, 14), (2137, 2), (2140, 2),
  (2141, Int.negSucc 1), (2147, Int.negSucc 7), (2148, 8), (2149, Int.negSucc 7), (2150, 8), (2151, Int.negSucc 7), (2160, Int.negSucc 11), (2161, Int.negSucc 11),
  (2162, Int.negSucc 5), (2163, 6), (2164, Int.negSucc 11), (2165, Int.negSucc 11), (2166, Int.negSucc 5), (2167, 6), (2168, Int.negSucc 47), (2169, Int.negSucc 47),
  (2170, Int.negSucc 41), (2171, 42), (2172, 20), (2173, 20), (2174, 14), (2175, Int.negSucc 13), (2184, 2), (2186, 2),
  (2187, Int.negSucc 1), (2188, Int.negSucc 1), (2189, Int.negSucc 1), (2190, Int.negSucc 3), (2193, Int.negSucc 3), (2194, 8), (2197, Int.negSucc 3), (2198, 8)
]

def block11 : SparseRow.Row := [
  (2199, 8), (2208, Int.negSucc 47), (2209, 4), (2210, Int.negSucc 3), (2211, Int.negSucc 3), (2212, Int.negSucc 23), (2213, 4), (2214, Int.negSucc 3),
  (2215, Int.negSucc 3), (2216, 28), (2217, Int.negSucc 3), (2218, 4), (2219, 4), (2220, 8), (2221, Int.negSucc 3), (2222, 4),
  (2223, 4), (2225, Int.negSucc 5), (2226, Int.negSucc 5), (2227, 4), (2229, Int.negSucc 5), (2230, Int.negSucc 5), (2231, 4), (2232, Int.negSucc 3),
  (2234, 4), (2236, 8), (2238, Int.negSucc 7), (2244, 8), (2247, 8), (2249, Int.negSucc 7), (2250, 16), (2251, Int.negSucc 7),
  (2252, Int.negSucc 47), (2253, Int.negSucc 7), (2254, 16), (2255, Int.negSucc 55), (2257, 8), (2258, Int.negSucc 1), (2259, 6), (2262, 2),
  (2263, Int.negSucc 9), (2265, Int.negSucc 13), (2266, 2), (2267, Int.negSucc 19), (2269, Int.negSucc 11), (2270, 2), (2271, Int.negSucc 21), (2272, Int.negSucc 1),
  (2278, Int.negSucc 1), (2279, 2), (2280, 3), (2284, 2), (2285, 6), (2288, Int.negSucc 55), (2290, 8), (2291, Int.negSucc 63),
  (2292, 64), (2293, 8), (2294, 64), (2295, Int.negSucc 7), (2296, 64), (2297, 40), (2299, 24), (2300, 16),
  (2301, Int.negSucc 39), (2302, 16), (2303, 40)
]

end Binding1

end Brent.Paper2.ActualJacobianKernel
