import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding2

def block0 : SparseRow.Row := [
  (0, 14), (1, Int.negSucc 7), (2, 2), (3, Int.negSucc 19), (4, Int.negSucc 17), (5, 24), (6, 34), (7, 12),
  (8, 20), (9, Int.negSucc 25), (10, Int.negSucc 35), (11, Int.negSucc 13), (13, 6), (14, 16), (15, Int.negSucc 5), (16, Int.negSucc 1),
  (24, Int.negSucc 2), (25, Int.negSucc 0), (29, Int.negSucc 0), (32, Int.negSucc 11), (33, 12), (35, Int.negSucc 11), (36, Int.negSucc 3), (37, 4),
  (39, Int.negSucc 3), (40, 10), (41, Int.negSucc 3), (42, 2), (43, 2), (44, Int.negSucc 5), (46, Int.negSucc 1), (47, 2),
  (48, 14), (49, 2), (50, Int.negSucc 1), (51, Int.negSucc 1), (52, Int.negSucc 17), (53, Int.negSucc 1), (54, 2), (55, 2),
  (56, 16), (57, Int.negSucc 1), (58, 2), (59, 2), (60, 20), (61, 2), (62, Int.negSucc 1), (63, Int.negSucc 1),
  (64, Int.negSucc 3), (65, Int.negSucc 4), (66, Int.negSucc 0), (67, Int.negSucc 1), (68, 4), (69, 3), (70, 1), (73, 3),
  (75, 3), (77, 6), (79, 6), (81, 4), (82, 12), (83, Int.negSucc 15), (84, 8), (85, Int.negSucc 3),
  (86, Int.negSucc 11), (87, 24), (88, 48), (91, 48), (92, Int.negSucc 23), (95, Int.negSucc 23), (96, 3), (98, Int.negSucc 8),
  (99, 5), (100, Int.negSucc 2), (102, 7), (103, Int.negSucc 4), (104, Int.negSucc 2), (106, 22), (107, Int.negSucc 4), (108, Int.negSucc 2),
  (110, 16), (111, Int.negSucc 4), (114, Int.negSucc 0), (115, 1), (117, 1), (121, Int.negSucc 8), (122, Int.negSucc 0), (123, 1),
  (129, 16), (130, Int.negSucc 15), (132, 8), (135, 8), (137, 8), (138, Int.negSucc 7), (140, 8), (143, 8),
  (144, 6), (145, Int.negSucc 11), (147, 10), (148, 6), (149, Int.negSucc 11), (150, Int.negSucc 11), (151, 22), (152, Int.negSucc 5),
  (153, Int.negSucc 11), (154, 30), (156, Int.negSucc 5), (157, Int.negSucc 11), (158, 14), (159, Int.negSucc 15), (160, Int.negSucc 0), (161, Int.negSucc 0),
  (168, 4), (169, Int.negSucc 6), (170, Int.negSucc 11), (171, 3), (172, Int.negSucc 4), (173, Int.negSucc 8), (175, Int.negSucc 3), (176, Int.negSucc 3),
  (177, Int.negSucc 43), (178, 40), (179, 4), (180, Int.negSucc 3), (181, Int.negSucc 43), (182, 32), (183, 12), (186, Int.negSucc 7)
]

def block1 : SparseRow.Row := [
  (187, 4), (190, 16), (191, Int.negSucc 19), (192, Int.negSucc 1), (193, Int.negSucc 11), (194, 6), (195, 4), (196, 6),
  (197, 16), (198, Int.negSucc 1), (199, Int.negSucc 7), (200, Int.negSucc 15), (201, Int.negSucc 25), (202, Int.negSucc 7), (203, 18), (204, Int.negSucc 11),
  (205, Int.negSucc 21), (206, Int.negSucc 3), (207, 14), (209, 2), (210, Int.negSucc 0), (211, Int.negSucc 0), (213, 2), (214, Int.negSucc 0),
  (215, Int.negSucc 0), (216, Int.negSucc 2), (218, 3), (219, 3), (220, 6), (222, Int.negSucc 5), (223, Int.negSucc 5), (231, Int.negSucc 7),
  (233, Int.negSucc 1), (234, Int.negSucc 5), (237, Int.negSucc 1), (238, Int.negSucc 5), (239, 28), (240, Int.negSucc 15), (241, Int.negSucc 13), (242, Int.negSucc 3),
  (243, 2), (244, 20), (245, 18), (247, 2), (248, Int.negSucc 13), (249, Int.negSucc 15), (250, 34), (251, Int.negSucc 31),
  (252, Int.negSucc 21), (253, Int.negSucc 19), (254, 2), (255, Int.negSucc 3), (260, Int.negSucc 3), (261, Int.negSucc 3), (262, Int.negSucc 0), (263, Int.negSucc 0),
  (265, 5), (267, 5), (268, Int.negSucc 3), (269, Int.negSucc 2), (270, Int.negSucc 0), (276, Int.negSucc 9), (279, Int.negSucc 3), (280, 18),
  (281, Int.negSucc 17), (282, 18), (284, 10), (287, 4), (289, Int.negSucc 5), (291, Int.negSucc 1), (293, 6), (297, 6),
  (299, 15), (301, 6), (303, 9), (305, 2), (310, Int.negSucc 0), (311, 1), (313, Int.negSucc 4), (317, 1),
  (318, 1), (319, Int.negSucc 0), (320, 8), (321, Int.negSucc 23), (322, Int.negSucc 31), (323, 48), (325, 8), (327, Int.negSucc 7),
  (328, Int.negSucc 7), (330, 32), (331, Int.negSucc 23), (333, Int.negSucc 23), (335, 24), (336, 10), (338, 18), (339, Int.negSucc 7),
  (340, Int.negSucc 5), (341, 4), (342, Int.negSucc 13), (343, 4), (344, 8), (345, Int.negSucc 1), (346, 16), (347, Int.negSucc 5),
  (348, 12), (349, 22), (350, 4), (351, Int.negSucc 13), (352, 9), (355, Int.negSucc 4), (356, 1), (359, Int.negSucc 0),
  (363, 4), (371, 4), (373, Int.negSucc 1), (374, Int.negSucc 5), (379, 2), (381, Int.negSucc 1), (382, Int.negSucc 5), (385, Int.negSucc 5),
  (386, Int.negSucc 3), (387, 18), (389, 6), (390, 4), (391, Int.negSucc 17), (394, 26), (395, 26), (398, 18)
]

def block2 : SparseRow.Row := [
  (399, 18), (401, 6), (403, 2), (405, Int.negSucc 9), (407, Int.negSucc 1), (409, 6), (411, Int.negSucc 1), (413, 12),
  (415, Int.negSucc 1), (417, Int.negSucc 3), (418, 4), (419, 4), (420, Int.negSucc 3), (421, 8), (422, Int.negSucc 7), (423, Int.negSucc 7),
  (424, Int.negSucc 23), (425, 22), (427, Int.negSucc 19), (428, 6), (429, Int.negSucc 7), (430, Int.negSucc 5), (431, 10), (433, Int.negSucc 0),
  (434, 1), (435, 1), (436, Int.negSucc 19), (437, Int.negSucc 0), (438, 1), (439, 1), (440, 1), (441, Int.negSucc 0),
  (442, 1), (443, 1), (444, 17), (445, 1), (446, Int.negSucc 0), (447, Int.negSucc 0), (448, 1), (449, 8),
  (450, 9), (451, 7), (453, 1), (454, 1), (455, 1), (456, Int.negSucc 0), (457, Int.negSucc 4), (458, Int.negSucc 5),
  (459, Int.negSucc 3), (465, Int.negSucc 7), (466, Int.negSucc 23), (467, 32), (468, 8), (471, 8), (472, Int.negSucc 119), (473, Int.negSucc 7),
  (474, Int.negSucc 23), (475, Int.negSucc 87), (476, 8), (479, 8), (480, 2), (481, 12), (482, Int.negSucc 5), (483, Int.negSucc 3),
  (484, Int.negSucc 5), (485, Int.negSucc 15), (486, 2), (487, 8), (488, 28), (489, 18), (490, 36), (491, Int.negSucc 25),
  (492, 8), (493, 18), (495, Int.negSucc 9), (497, 2), (499, 2), (500, Int.negSucc 3), (501, Int.negSucc 2), (502, Int.negSucc 0),
  (505, Int.negSucc 4), (507, Int.negSucc 4), (508, 4), (509, 4), (510, 1), (511, 1), (513, 2), (514, 6),
  (519, Int.negSucc 1), (521, Int.negSucc 1), (522, Int.negSucc 5), (523, 6), (527, 6), (529, 14), (530, 2), (531, 16),
  (533, Int.negSucc 3), (534, 18), (535, Int.negSucc 13), (536, 4), (537, 8), (538, Int.negSucc 1), (539, 10), (541, 14),
  (542, 18), (543, 4), (547, Int.negSucc 7), (553, Int.negSucc 5), (554, Int.negSucc 5), (555, 8), (557, Int.negSucc 1), (558, Int.negSucc 1),
  (561, Int.negSucc 7), (562, 2), (563, 4), (564, 2), (568, Int.negSucc 29), (569, 22), (570, Int.negSucc 13), (571, Int.negSucc 9),
  (572, 2), (576, Int.negSucc 2), (579, Int.negSucc 4), (580, 3), (582, 2), (583, 5), (584, Int.negSucc 2), (586, Int.negSucc 6)
]

def block3 : SparseRow.Row := [
  (587, Int.negSucc 4), (588, Int.negSucc 2), (590, Int.negSucc 4), (591, Int.negSucc 4), (592, 14), (593, Int.negSucc 1), (594, Int.negSucc 12), (595, Int.negSucc 12),
  (596, 1), (598, Int.negSucc 0), (599, Int.negSucc 0), (600, Int.negSucc 10), (601, 2), (602, 10), (603, 10), (608, Int.negSucc 7),
  (611, Int.negSucc 7), (613, Int.negSucc 7), (614, 8), (616, Int.negSucc 7), (617, 120), (618, Int.negSucc 119), (619, Int.negSucc 7), (621, Int.negSucc 7),
  (622, 8), (624, Int.negSucc 5), (626, 14), (627, Int.negSucc 9), (628, Int.negSucc 5), (630, 22), (631, Int.negSucc 9), (632, 6),
  (634, Int.negSucc 43), (635, 10), (636, 6), (638, Int.negSucc 23), (639, 10), (648, Int.negSucc 10), (649, Int.negSucc 7), (650, 8),
  (651, Int.negSucc 2), (653, 8), (654, 3), (655, 3), (656, 4), (659, 4), (660, 4), (661, 8),
  (662, Int.negSucc 7), (663, 4), (672, Int.negSucc 26), (675, Int.negSucc 2), (676, Int.negSucc 4), (678, 4), (679, 5), (680, 10),
  (682, Int.negSucc 12), (683, 3), (684, Int.negSucc 13), (686, Int.negSucc 4), (687, 5), (688, 1), (689, 10), (690, Int.negSucc 0),
  (691, 1), (697, 4), (700, 1), (704, 24), (705, 8), (708, Int.negSucc 23), (709, 24), (710, Int.negSucc 39),
  (711, Int.negSucc 7), (713, Int.negSucc 7), (715, 24), (716, Int.negSucc 7), (717, 8), (718, Int.negSucc 23), (719, 8), (720, 6),
  (721, 8), (722, Int.negSucc 25), (723, 24), (724, Int.negSucc 1), (725, Int.negSucc 3), (726, 22), (727, Int.negSucc 19), (728, 4),
  (729, 6), (730, Int.negSucc 23), (731, 22), (732, 16), (733, 14), (734, 4), (735, Int.negSucc 1), (739, 4),
  (740, 1), (743, Int.negSucc 0), (744, 3), (747, Int.negSucc 6), (753, Int.negSucc 9), (754, 10), (755, Int.negSucc 3), (756, 2),
  (757, Int.negSucc 1), (758, 2), (760, Int.negSucc 29), (761, 20), (762, Int.negSucc 19), (763, Int.negSucc 3), (764, 2), (765, Int.negSucc 1),
  (766, 2), (768, Int.negSucc 43), (769, Int.negSucc 11), (770, 2), (771, 2), (772, Int.negSucc 31), (773, Int.negSucc 23), (774, 2),
  (775, 2), (776, 10), (777, Int.negSucc 17), (778, Int.negSucc 1), (779, Int.negSucc 1), (780, 26), (781, Int.negSucc 1), (782, Int.negSucc 1)
]

def block4 : SparseRow.Row := [
  (783, Int.negSucc 1), (785, Int.negSucc 3), (786, Int.negSucc 2), (787, Int.negSucc 2), (789, Int.negSucc 7), (790, Int.negSucc 3), (791, Int.negSucc 3), (793, Int.negSucc 2),
  (794, Int.negSucc 2), (796, Int.negSucc 5), (798, 6), (800, 4), (801, Int.negSucc 3), (802, Int.negSucc 23), (803, 28), (804, Int.negSucc 11),
  (805, Int.negSucc 3), (806, Int.negSucc 31), (807, 20), (808, 8), (811, 12), (812, 56), (814, 24), (815, 36),
  (816, 6), (818, 10), (819, Int.negSucc 11), (820, Int.negSucc 1), (821, 8), (822, 18), (823, Int.negSucc 3), (824, 24),
  (825, Int.negSucc 29), (826, Int.negSucc 39), (827, Int.negSucc 17), (828, 4), (829, Int.negSucc 9), (830, Int.negSucc 19), (831, 2), (836, Int.negSucc 2),
  (837, Int.negSucc 7), (839, Int.negSucc 2), (840, 5), (842, Int.negSucc 4), (844, Int.negSucc 1), (845, Int.negSucc 7), (846, Int.negSucc 0), (847, Int.negSucc 2),
  (852, Int.negSucc 5), (854, Int.negSucc 1), (855, 2), (856, 18), (857, Int.negSucc 17), (859, 18), (860, 6), (862, 2),
  (863, Int.negSucc 1), (866, 2), (867, 2), (868, 2), (869, 8), (870, 16), (871, Int.negSucc 1), (873, Int.negSucc 29),
  (874, Int.negSucc 1), (875, Int.negSucc 31), (876, Int.negSucc 1), (877, Int.negSucc 9), (878, Int.negSucc 15), (880, Int.negSucc 4), (881, 3), (882, 7),
  (883, 5), (884, Int.negSucc 12), (885, Int.negSucc 18), (886, 5), (887, Int.negSucc 10), (888, 11), (889, Int.negSucc 2), (890, Int.negSucc 12),
  (891, Int.negSucc 4), (892, Int.negSucc 10), (893, Int.negSucc 18), (894, 3), (895, Int.negSucc 10), (897, Int.negSucc 1), (898, 2), (900, 2),
  (901, 6), (903, Int.negSucc 3), (904, Int.negSucc 17), (905, 20), (906, Int.negSucc 7), (907, Int.negSucc 11), (908, Int.negSucc 1), (909, Int.negSucc 5),
  (910, 2), (911, 2), (912, 14), (913, Int.negSucc 19), (914, 10), (915, 32), (916, 6), (917, Int.negSucc 11),
  (918, 2), (919, 24), (920, 16), (921, Int.negSucc 9), (922, 20), (923, Int.negSucc 1), (924, Int.negSucc 3), (925, 10),
  (927, Int.negSucc 21), (928, Int.negSucc 1), (930, 2), (932, Int.negSucc 0), (933, 8), (934, 4), (935, 3), (936, 5),
  (938, Int.negSucc 4), (941, Int.negSucc 7), (942, Int.negSucc 2), (943, Int.negSucc 2), (945, 2), (946, Int.negSucc 5), (950, 2), (953, Int.negSucc 1)
]

def block5 : SparseRow.Row := [
  (958, Int.negSucc 5), (960, Int.negSucc 5), (962, 8), (963, Int.negSucc 9), (964, 6), (966, Int.negSucc 3), (967, 10), (968, 6),
  (970, Int.negSucc 37), (971, 10), (972, Int.negSucc 5), (974, 2), (975, Int.negSucc 9), (977, Int.negSucc 1), (979, Int.negSucc 1), (984, Int.negSucc 3),
  (985, Int.negSucc 5), (986, Int.negSucc 0), (987, Int.negSucc 2), (988, Int.negSucc 3), (989, Int.negSucc 2), (990, Int.negSucc 0), (993, Int.negSucc 23), (994, 24),
  (997, Int.negSucc 7), (998, 8), (1000, Int.negSucc 3), (1003, Int.negSucc 3), (1004, 4), (1005, 8), (1006, Int.negSucc 7), (1007, 4),
  (1009, 4), (1010, 6), (1011, Int.negSucc 9), (1012, Int.negSucc 11), (1013, 18), (1014, Int.negSucc 9), (1015, Int.negSucc 19), (1016, Int.negSucc 5),
  (1017, 8), (1019, Int.negSucc 13), (1020, 6), (1021, 18), (1022, 8), (1023, Int.negSucc 19), (1024, Int.negSucc 1), (1025, 2),
  (1026, 2), (1027, 10), (1028, Int.negSucc 1), (1029, 2), (1030, 2), (1031, 2), (1032, Int.negSucc 5), (1033, Int.negSucc 11),
  (1034, Int.negSucc 11), (1035, 14), (1037, Int.negSucc 1), (1038, Int.negSucc 1), (1040, Int.negSucc 1), (1042, 14), (1043, Int.negSucc 19), (1047, Int.negSucc 15),
  (1048, Int.negSucc 1), (1051, Int.negSucc 3), (1055, Int.negSucc 15), (1057, 6), (1059, 5), (1061, Int.negSucc 5), (1063, Int.negSucc 2), (1065, 6),
  (1067, Int.negSucc 1), (1069, 6), (1076, 3), (1077, 2), (1078, Int.negSucc 3), (1079, Int.negSucc 3), (1080, Int.negSucc 4), (1082, 5),
  (1083, 5), (1084, 2), (1085, 2), (1086, Int.negSucc 2), (1087, Int.negSucc 2), (1092, 8), (1094, Int.negSucc 31), (1095, 24),
  (1097, 72), (1099, Int.negSucc 71), (1100, Int.negSucc 7), (1102, 32), (1103, Int.negSucc 23), (1104, 2), (1105, 4), (1106, 6),
  (1107, Int.negSucc 15), (1108, 2), (1109, Int.negSucc 7), (1110, Int.negSucc 1), (1111, 20), (1112, Int.negSucc 11), (1113, 18), (1114, Int.negSucc 7),
  (1115, Int.negSucc 29), (1116, Int.negSucc 7), (1117, 14), (1118, Int.negSucc 3), (1119, Int.negSucc 25), (1120, 1), (1121, Int.negSucc 1), (1124, Int.negSucc 2),
  (1125, 2), (1126, 2), (1127, 2), (1128, 3), (1130, Int.negSucc 2), (1131, Int.negSucc 2), (1132, 6), (1134, Int.negSucc 5),
  (1135, Int.negSucc 5), (1137, Int.negSucc 1), (1138, 4), (1141, 2), (1146, 24), (1150, Int.negSucc 11), (1153, Int.negSucc 3), (1155, 4)
]

def block6 : SparseRow.Row := [
  (1157, 4), (1159, Int.negSucc 3), (1160, Int.negSucc 13), (1161, Int.negSucc 19), (1162, 20), (1163, Int.negSucc 13), (1164, Int.negSucc 5), (1165, Int.negSucc 11),
  (1166, 20), (1167, Int.negSucc 13), (1169, 10), (1171, 2), (1173, 10), (1175, 2), (1176, 6), (1178, Int.negSucc 5),
  (1179, Int.negSucc 7), (1180, 2), (1181, Int.negSucc 13), (1182, Int.negSucc 1), (1184, 10), (1185, Int.negSucc 3), (1186, 8), (1187, 4),
  (1188, Int.negSucc 5), (1190, Int.negSucc 3), (1191, Int.negSucc 7), (1192, 34), (1193, Int.negSucc 29), (1194, 26), (1195, 6), (1196, 4),
  (1198, Int.negSucc 3), (1200, 16), (1201, Int.negSucc 9), (1202, 20), (1203, Int.negSucc 1), (1204, Int.negSucc 23), (1205, 30), (1206, Int.negSucc 19),
  (1207, Int.negSucc 41), (1208, 18), (1209, Int.negSucc 11), (1210, 22), (1212, 18), (1213, Int.negSucc 23), (1214, 14), (1215, 36),
  (1217, Int.negSucc 1), (1218, Int.negSucc 1), (1219, Int.negSucc 1), (1224, 1), (1225, Int.negSucc 1), (1226, Int.negSucc 0), (1227, Int.negSucc 2), (1228, 1),
  (1229, 1), (1230, 2), (1234, 12), (1238, 4), (1241, 2), (1242, Int.negSucc 3), (1245, Int.negSucc 1), (1248, Int.negSucc 1),
  (1252, Int.negSucc 1), (1253, Int.negSucc 15), (1256, Int.negSucc 1), (1257, Int.negSucc 9), (1260, Int.negSucc 1), (1261, 2), (1267, 4), (1271, 4),
  (1273, 3), (1274, 3), (1277, Int.negSucc 5), (1278, Int.negSucc 5), (1284, Int.negSucc 15), (1286, Int.negSucc 15), (1289, 4), (1290, Int.negSucc 11),
  (1291, 16), (1292, 56), (1293, 4), (1294, 44), (1295, 16), (1296, 20), (1297, Int.negSucc 13), (1298, 20),
  (1299, Int.negSucc 1), (1300, Int.negSucc 15), (1301, 22), (1302, 20), (1303, Int.negSucc 1), (1304, 28), (1305, Int.negSucc 27), (1306, Int.negSucc 1),
  (1307, Int.negSucc 1), (1308, Int.negSucc 3), (1309, 4), (1310, 10), (1311, 10), (1312, Int.negSucc 3), (1314, 2), (1318, Int.negSucc 1),
  (1320, Int.negSucc 5), (1321, Int.negSucc 1), (1323, Int.negSucc 1), (1325, Int.negSucc 1), (1327, Int.negSucc 1), (1328, 2), (1329, Int.negSucc 3), (1330, Int.negSucc 9),
  (1331, 6), (1332, Int.negSucc 1), (1334, Int.negSucc 5), (1335, 2), (1336, Int.negSucc 3), (1338, 8), (1340, 4), (1342, Int.negSucc 7),
  (1344, Int.negSucc 5), (1346, Int.negSucc 9), (1347, 12), (1348, 10), (1349, Int.negSucc 3), (1350, 6), (1351, Int.negSucc 15), (1352, Int.negSucc 19)
]

def block7 : SparseRow.Row := [
  (1353, 26), (1354, 36), (1355, 14), (1356, Int.negSucc 7), (1357, 14), (1358, 24), (1359, 2), (1362, 1),
  (1363, Int.negSucc 0), (1365, 2), (1366, Int.negSucc 0), (1367, 1), (1369, Int.negSucc 2), (1373, Int.negSucc 5), (1377, Int.negSucc 5), (1378, Int.negSucc 1),
  (1379, 8), (1380, Int.negSucc 3), (1381, 10), (1382, 2), (1383, Int.negSucc 11), (1384, Int.negSucc 23), (1385, 24), (1387, Int.negSucc 23),
  (1388, 12), (1389, Int.negSucc 11), (1391, 12), (1393, 12), (1395, 26), (1397, 12), (1399, 10), (1401, 12),
  (1403, 16), (1405, 12), (1407, 28), (1417, 11), (1418, 11), (1419, Int.negSucc 3), (1423, 4), (1424, 4),
  (1425, Int.negSucc 7), (1426, Int.negSucc 15), (1427, 20), (1428, 4), (1430, Int.negSucc 15), (1431, 12), (1440, Int.negSucc 1), (1441, 2),
  (1444, 2), (1445, 2), (1448, Int.negSucc 1), (1452, 2), (1453, 20), (1456, 9), (1459, Int.negSucc 4), (1460, Int.negSucc 10),
  (1463, 7), (1464, 3), (1467, Int.negSucc 2), (1468, 6), (1471, Int.negSucc 5), (1473, Int.negSucc 3), (1474, 12), (1475, Int.negSucc 15),
  (1476, 8), (1477, 4), (1478, Int.negSucc 3), (1479, 16), (1480, 48), (1482, 48), (1484, Int.negSucc 23), (1486, Int.negSucc 23),
  (1488, 4), (1489, 4), (1490, 10), (1491, Int.negSucc 9), (1493, 2), (1494, 2), (1495, Int.negSucc 3), (1496, Int.negSucc 33),
  (1497, Int.negSucc 3), (1498, Int.negSucc 39), (1499, 10), (1500, Int.negSucc 1), (1501, Int.negSucc 1), (1502, Int.negSucc 3), (1503, 4), (1504, 8),
  (1505, Int.negSucc 5), (1506, Int.negSucc 5), (1507, Int.negSucc 3), (1509, Int.negSucc 5), (1510, Int.negSucc 7), (1511, 2), (1512, Int.negSucc 5), (1513, Int.negSucc 1),
  (1514, 8), (1517, 8), (1518, 8), (1522, 20), (1523, 6), (1524, Int.negSucc 1), (1526, Int.negSucc 5), (1527, 2),
  (1530, Int.negSucc 7), (1531, Int.negSucc 11), (1532, 2), (1534, 8), (1536, Int.negSucc 33), (1537, Int.negSucc 31), (1538, 14), (1539, Int.negSucc 15),
  (1540, 38), (1541, 36), (1542, Int.negSucc 17), (1543, 20), (1544, 8), (1545, 6), (1546, 12), (1547, Int.negSucc 9),
  (1548, 20), (1549, 18), (1551, 2), (1554, Int.negSucc 0), (1555, 1), (1558, Int.negSucc 0), (1559, 1), (1561, 3)
]

def block8 : SparseRow.Row := [
  (1565, Int.negSucc 5), (1572, Int.negSucc 7), (1573, 8), (1574, Int.negSucc 7), (1577, Int.negSucc 9), (1578, 10), (1579, Int.negSucc 3), (1580, 28),
  (1581, Int.negSucc 37), (1582, 38), (1583, Int.negSucc 3), (1584, 6), (1585, Int.negSucc 11), (1586, Int.negSucc 9), (1588, Int.negSucc 5), (1589, 12),
  (1590, 10), (1592, Int.negSucc 5), (1593, Int.negSucc 11), (1594, 40), (1595, Int.negSucc 17), (1596, 6), (1597, 12), (1598, Int.negSucc 7),
  (1599, 2), (1600, 1), (1601, Int.negSucc 0), (1603, Int.negSucc 1), (1609, 4), (1610, Int.negSucc 0), (1611, Int.negSucc 0), (1612, Int.negSucc 2),
  (1615, 3), (1617, Int.negSucc 23), (1619, 20), (1621, Int.negSucc 7), (1622, 16), (1623, Int.negSucc 3), (1624, Int.negSucc 3), (1625, 12),
  (1626, Int.negSucc 11), (1628, 4), (1629, Int.negSucc 11), (1631, 12), (1633, Int.negSucc 3), (1634, 20), (1635, Int.negSucc 15), (1637, Int.negSucc 3),
  (1638, Int.negSucc 15), (1639, 20), (1640, 10), (1641, 4), (1642, 32), (1643, Int.negSucc 25), (1644, Int.negSucc 1), (1645, 4),
  (1646, Int.negSucc 7), (1647, 2), (1650, Int.negSucc 1), (1654, Int.negSucc 1), (1656, 12), (1657, 8), (1658, 6), (1659, 8),
  (1660, 2), (1662, 2), (1665, 4), (1666, Int.negSucc 7), (1667, 4), (1668, 4), (1670, Int.negSucc 3), (1671, 8),
  (1672, 6), (1674, 4), (1676, Int.negSucc 5), (1678, Int.negSucc 3), (1680, 10), (1681, Int.negSucc 3), (1682, 14), (1683, Int.negSucc 7),
  (1684, Int.negSucc 5), (1685, 12), (1686, Int.negSucc 1), (1687, Int.negSucc 23), (1689, 6), (1690, 4), (1691, Int.negSucc 17), (1692, 12),
  (1693, Int.negSucc 5), (1694, 16), (1695, Int.negSucc 5), (1699, 4), (1701, 1), (1702, 1), (1705, Int.negSucc 8), (1706, Int.negSucc 8),
  (1707, 4), (1714, 4), (1717, 2), (1722, 2), (1725, 2), (1728, Int.negSucc 0), (1729, Int.negSucc 0), (1732, Int.negSucc 0),
  (1733, Int.negSucc 20), (1736, Int.negSucc 0), (1740, 1), (1741, 18), (1748, 1), (1749, 11), (1750, 12), (1751, 10),
  (1753, 5), (1754, 5), (1755, 5), (1756, 1), (1757, 12), (1758, 13), (1759, 11), (1765, 8),
  (1766, Int.negSucc 23), (1767, 32), (1768, 72), (1770, 72), (1773, Int.negSucc 7), (1774, 24), (1775, Int.negSucc 31), (1777, Int.negSucc 0)
]

def block9 : SparseRow.Row := [
  (1778, 1), (1779, Int.negSucc 19), (1781, Int.negSucc 32), (1782, Int.negSucc 0), (1783, 22), (1786, 1), (1787, Int.negSucc 26), (1789, 30),
  (1790, 1), (1791, Int.negSucc 24), (1793, Int.negSucc 0), (1794, Int.negSucc 0), (1795, Int.negSucc 0), (1796, Int.negSucc 0), (1797, 2), (1801, 4),
  (1802, 4), (1803, 4), (1804, 7), (1805, 7), (1806, 2), (1808, 72), (1809, Int.negSucc 87), (1810, 72),
  (1811, 88), (1812, Int.negSucc 87), (1813, Int.negSucc 71), (1814, Int.negSucc 55), (1815, 40), (1816, Int.negSucc 23), (1817, Int.negSucc 63), (1818, Int.negSucc 23),
  (1819, 64), (1820, 96), (1821, 64), (1822, 64), (1823, Int.negSucc 31), (1824, Int.negSucc 0), (1825, Int.negSucc 8), (1828, Int.negSucc 0),
  (1829, 7), (1832, 1), (1833, Int.negSucc 7), (1836, Int.negSucc 0), (1837, Int.negSucc 1), (1840, Int.negSucc 1), (1845, 1), (1848, 5),
  (1852, Int.negSucc 0), (1853, Int.negSucc 0), (1857, Int.negSucc 7), (1858, 24), (1859, Int.negSucc 31), (1860, Int.negSucc 7), (1862, Int.negSucc 7), (1864, 24),
  (1865, 8), (1867, 32), (1868, 24), (1870, 24), (1872, 32), (1874, Int.negSucc 1), (1875, Int.negSucc 1), (1876, Int.negSucc 31),
  (1878, 2), (1879, 2), (1880, 2), (1881, Int.negSucc 1), (1882, 2), (1883, 2), (1884, 30), (1885, Int.negSucc 13),
  (1886, Int.negSucc 1), (1887, Int.negSucc 1), (1888, 6), (1890, 1), (1891, Int.negSucc 0), (1892, Int.negSucc 3), (1895, 4), (1896, 3),
  (1899, Int.negSucc 2), (1901, Int.negSucc 5), (1903, Int.negSucc 5), (1904, Int.negSucc 15), (1906, 8), (1907, Int.negSucc 27), (1908, 16), (1910, 8),
  (1911, 12), (1912, 44), (1913, 4), (1914, 28), (1915, 16), (1916, Int.negSucc 19), (1917, Int.negSucc 3), (1918, Int.negSucc 15),
  (1919, Int.negSucc 3), (1921, 6), (1922, 16), (1923, Int.negSucc 5), (1924, 16), (1925, Int.negSucc 9), (1927, Int.negSucc 21), (1928, 10),
  (1929, Int.negSucc 3), (1930, 6), (1931, Int.negSucc 15), (1932, Int.negSucc 1), (1933, 8), (1934, 18), (1935, Int.negSucc 3), (1937, 7),
  (1938, 7), (1939, 4), (1941, 1), (1942, 1), (1945, Int.negSucc 3), (1946, Int.negSucc 3), (1947, Int.negSucc 3), (1953, Int.negSucc 5),
  (1954, Int.negSucc 1), (1955, 8), (1956, 2), (1957, Int.negSucc 1), (1959, 2), (1960, Int.negSucc 29), (1961, 24), (1962, Int.negSucc 1)
]

def block10 : SparseRow.Row := [
  (1963, Int.negSucc 21), (1964, 2), (1965, Int.negSucc 1), (1967, 2), (1969, 12), (1971, 8), (1973, Int.negSucc 11), (1975, Int.negSucc 3),
  (1977, 12), (1979, 6), (1981, Int.negSucc 11), (1983, 14), (1984, Int.negSucc 1), (1987, 2), (1992, 4), (1996, 7),
  (1999, Int.negSucc 2), (2001, 24), (2003, Int.negSucc 23), (2005, 8), (2007, Int.negSucc 7), (2008, 4), (2009, Int.negSucc 7), (2010, Int.negSucc 15),
  (2011, 20), (2012, Int.negSucc 3), (2014, 16), (2015, Int.negSucc 11), (2016, Int.negSucc 21), (2017, Int.negSucc 0), (2018, 1), (2019, 1),
  (2020, Int.negSucc 5), (2021, Int.negSucc 0), (2022, 1), (2023, 1), (2024, 5), (2025, 1), (2026, Int.negSucc 0), (2027, Int.negSucc 0),
  (2028, Int.negSucc 14), (2029, Int.negSucc 0), (2030, 1), (2031, 1), (2032, 9), (2033, Int.negSucc 0), (2036, 1), (2041, Int.negSucc 0),
  (2048, 16), (2051, 16), (2053, Int.negSucc 7), (2054, Int.negSucc 23), (2055, 32), (2056, 8), (2059, 8), (2061, Int.negSucc 7),
  (2062, Int.negSucc 23), (2063, 32), (2064, 3), (2066, 10), (2067, Int.negSucc 2), (2068, Int.negSucc 10), (2070, Int.negSucc 5), (2071, 5),
  (2072, 4), (2074, 3), (2075, Int.negSucc 2), (2076, 8), (2078, 3), (2079, Int.negSucc 4), (2081, Int.negSucc 2), (2088, 4),
  (2090, Int.negSucc 1), (2091, Int.negSucc 3), (2093, Int.negSucc 0), (2094, Int.negSucc 0), (2095, Int.negSucc 0), (2096, Int.negSucc 7), (2097, 32), (2098, Int.negSucc 47),
  (2099, 8), (2100, 8), (2101, 16), (2102, Int.negSucc 7), (2103, Int.negSucc 15), (2104, Int.negSucc 103), (2105, 8), (2106, Int.negSucc 23),
  (2107, Int.negSucc 87), (2109, Int.negSucc 7), (2111, 24), (2112, Int.negSucc 39), (2113, Int.negSucc 37), (2114, 20), (2115, Int.negSucc 21), (2116, Int.negSucc 7),
  (2117, Int.negSucc 5), (2118, Int.negSucc 11), (2119, 10), (2120, 6), (2121, 4), (2122, 14), (2123, Int.negSucc 11), (2124, Int.negSucc 25),
  (2125, Int.negSucc 23), (2126, 6), (2127, Int.negSucc 7), (2137, 1), (2140, 11), (2141, Int.negSucc 0), (2144, Int.negSucc 9), (2147, Int.negSucc 3),
  (2148, Int.negSucc 5), (2149, Int.negSucc 3), (2150, 4), (2151, Int.negSucc 3), (2160, 34), (2161, 24), (2162, 42), (2163, Int.negSucc 31),
  (2164, Int.negSucc 5), (2165, Int.negSucc 15), (2166, 2), (2167, 8), (2168, 36), (2169, 26), (2170, 44), (2171, Int.negSucc 33)
]

def block11 : SparseRow.Row := [
  (2173, 10), (2174, Int.negSucc 7), (2175, Int.negSucc 1), (2184, 1), (2185, Int.negSucc 9), (2186, Int.negSucc 8), (2187, Int.negSucc 10), (2188, Int.negSucc 0),
  (2189, Int.negSucc 0), (2190, Int.negSucc 1), (2193, Int.negSucc 1), (2194, Int.negSucc 5), (2197, Int.negSucc 1), (2198, Int.negSucc 5), (2199, 4), (2208, 36),
  (2209, 2), (2210, Int.negSucc 1), (2211, Int.negSucc 1), (2212, 28), (2213, 2), (2214, Int.negSucc 1), (2215, Int.negSucc 1), (2216, Int.negSucc 5),
  (2217, Int.negSucc 1), (2218, 2), (2219, 2), (2220, Int.negSucc 25), (2221, Int.negSucc 1), (2222, 2), (2223, 2), (2225, Int.negSucc 7),
  (2226, Int.negSucc 2), (2227, Int.negSucc 2), (2229, Int.negSucc 7), (2230, Int.negSucc 2), (2231, Int.negSucc 2), (2232, 3), (2234, Int.negSucc 2), (2236, Int.negSucc 5),
  (2238, 6), (2244, Int.negSucc 15), (2247, Int.negSucc 15), (2249, Int.negSucc 3), (2250, Int.negSucc 11), (2251, 16), (2252, 56), (2253, Int.negSucc 3),
  (2254, Int.negSucc 11), (2255, 72), (2257, 4), (2258, Int.negSucc 0), (2259, 3), (2262, 1), (2263, Int.negSucc 4), (2265, 13),
  (2266, 1), (2267, 10), (2269, 9), (2270, 1), (2271, 4), (2272, Int.negSucc 0), (2278, Int.negSucc 0), (2279, 1),
  (2280, 4), (2284, Int.negSucc 3), (2285, Int.negSucc 6), (2288, Int.negSucc 7), (2290, 24), (2291, Int.negSucc 31), (2292, Int.negSucc 7), (2293, Int.negSucc 15),
  (2294, Int.negSucc 7), (2295, 16), (2296, 32), (2299, 32), (2300, 8), (2302, 8)
]

end Binding2

end Brent.Paper2.ActualJacobianKernel
