import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding3

def block0 : SparseRow.Row := [
  (0, 4), (1, Int.negSucc 7), (2, Int.negSucc 17), (3, 10), (4, 12), (5, Int.negSucc 15), (6, Int.negSucc 25), (7, 2),
  (9, 4), (10, 14), (11, Int.negSucc 13), (12, 20), (13, Int.negSucc 23), (14, Int.negSucc 33), (15, Int.negSucc 5), (16, 3),
  (20, Int.negSucc 4), (24, 12), (25, 14), (29, 14), (32, 28), (33, Int.negSucc 27), (35, 28), (36, 16),
  (37, Int.negSucc 15), (39, 16), (40, Int.negSucc 9), (41, Int.negSucc 3), (42, Int.negSucc 17), (43, 2), (44, 14), (46, 18),
  (47, 2), (48, 14), (49, 2), (50, 8), (51, Int.negSucc 1), (52, Int.negSucc 17), (53, Int.negSucc 1), (54, Int.negSucc 7),
  (55, 2), (56, Int.negSucc 13), (57, Int.negSucc 1), (58, Int.negSucc 7), (59, 2), (60, 30), (61, 2), (62, 8),
  (63, Int.negSucc 1), (64, 21), (65, 20), (66, Int.negSucc 0), (67, Int.negSucc 1), (68, Int.negSucc 20), (69, Int.negSucc 21), (70, 1),
  (73, 8), (75, 8), (77, 6), (79, 6), (81, 24), (82, Int.negSucc 7), (83, 24), (84, 8),
  (85, Int.negSucc 23), (86, 8), (87, Int.negSucc 15), (88, 28), (91, 28), (92, 36), (95, 36), (96, 8),
  (98, Int.negSucc 3), (100, Int.negSucc 7), (102, 2), (104, Int.negSucc 7), (106, 2), (108, Int.negSucc 7), (110, 6), (112, 5),
  (114, Int.negSucc 0), (115, 1), (117, 1), (120, 5), (121, 6), (122, Int.negSucc 0), (123, 1), (129, 56),
  (130, Int.negSucc 55), (132, Int.negSucc 111), (135, Int.negSucc 111), (137, 8), (138, Int.negSucc 7), (140, Int.negSucc 111), (143, Int.negSucc 111), (144, 16),
  (145, Int.negSucc 11), (147, Int.negSucc 59), (148, 16), (149, Int.negSucc 11), (150, Int.negSucc 31), (151, Int.negSucc 27), (152, Int.negSucc 15), (153, Int.negSucc 11),
  (155, Int.negSucc 79), (156, Int.negSucc 15), (157, Int.negSucc 11), (158, 44), (159, Int.negSucc 35), (160, Int.negSucc 0), (161, 4), (162, 5),
  (164, Int.negSucc 4), (166, 5), (168, Int.negSucc 0), (169, 13), (170, 13), (171, 3), (172, 10), (173, 16),
  (175, Int.negSucc 3), (176, 56), (177, 96), (178, Int.negSucc 69), (179, 34), (180, 56), (181, 96), (182, Int.negSucc 57)
]

def block1 : SparseRow.Row := [
  (183, 22), (186, Int.negSucc 57), (187, 54), (190, Int.negSucc 33), (191, 30), (192, Int.negSucc 11), (193, Int.negSucc 11), (194, Int.negSucc 33),
  (195, 14), (196, 16), (197, 16), (198, 38), (199, Int.negSucc 17), (200, Int.negSucc 15), (201, Int.negSucc 15), (202, Int.negSucc 37),
  (203, 18), (204, Int.negSucc 31), (205, Int.negSucc 31), (206, Int.negSucc 53), (207, 34), (209, 7), (210, 4), (211, 4),
  (213, 7), (214, 4), (215, 4), (216, Int.negSucc 7), (218, 8), (219, 8), (220, 6), (222, Int.negSucc 5),
  (223, Int.negSucc 5), (227, Int.negSucc 9), (231, 2), (233, Int.negSucc 1), (234, Int.negSucc 5), (237, Int.negSucc 1), (238, Int.negSucc 5), (239, 28),
  (240, 14), (241, 6), (242, Int.negSucc 3), (243, 32), (244, Int.negSucc 9), (245, Int.negSucc 1), (247, Int.negSucc 27), (248, Int.negSucc 13),
  (249, Int.negSucc 5), (250, 4), (251, Int.negSucc 31), (252, Int.negSucc 1), (253, Int.negSucc 9), (254, 12), (255, 16), (260, 21),
  (261, 21), (262, Int.negSucc 0), (263, Int.negSucc 0), (268, 21), (269, 22), (270, Int.negSucc 0), (276, 10), (279, 16),
  (280, 8), (281, Int.negSucc 7), (282, 8), (284, Int.negSucc 9), (287, Int.negSucc 15), (289, Int.negSucc 5), (291, Int.negSucc 11), (293, 6),
  (295, 10), (297, 6), (299, 10), (301, 6), (303, 14), (305, 2), (308, 5), (310, Int.negSucc 0),
  (311, 1), (316, Int.negSucc 4), (317, 11), (318, 1), (319, Int.negSucc 0), (320, Int.negSucc 111), (321, 96), (322, 48),
  (323, Int.negSucc 271), (325, 48), (327, Int.negSucc 47), (328, 112), (330, Int.negSucc 47), (331, 176), (333, Int.negSucc 63), (335, 64),
  (336, 20), (337, 20), (338, Int.negSucc 1), (339, Int.negSucc 17), (340, Int.negSucc 15), (341, Int.negSucc 15), (342, 6), (343, 14),
  (344, 48), (345, 48), (346, 26), (347, Int.negSucc 45), (348, Int.negSucc 7), (349, Int.negSucc 7), (350, 14), (351, 6),
  (352, Int.negSucc 5), (356, 1), (359, Int.negSucc 0), (363, Int.negSucc 5), (371, 14), (373, Int.negSucc 1), (374, Int.negSucc 5), (379, 2),
  (381, Int.negSucc 1), (382, Int.negSucc 5), (385, 4), (386, 16), (387, Int.negSucc 11), (389, Int.negSucc 3), (390, Int.negSucc 15), (391, 12)
]

def block2 : SparseRow.Row := [
  (394, 6), (395, 6), (398, 18), (399, 18), (401, 6), (403, 2), (405, Int.negSucc 9), (407, Int.negSucc 1),
  (409, 26), (410, 10), (411, 8), (412, 10), (413, 12), (415, Int.negSucc 1), (417, 6), (418, 14),
  (419, Int.negSucc 5), (420, Int.negSucc 3), (421, Int.negSucc 1), (422, Int.negSucc 17), (423, 2), (424, Int.negSucc 3), (425, 12), (427, Int.negSucc 9),
  (428, 6), (429, 2), (430, 14), (433, Int.negSucc 0), (434, Int.negSucc 3), (435, 1), (437, Int.negSucc 0), (438, Int.negSucc 3),
  (439, 1), (440, 26), (441, Int.negSucc 0), (442, Int.negSucc 3), (443, 1), (444, Int.negSucc 7), (445, 1), (446, 4),
  (447, Int.negSucc 0), (448, 6), (449, 3), (450, Int.negSucc 10), (451, Int.negSucc 12), (453, 1), (454, 1), (455, 1),
  (456, Int.negSucc 5), (457, Int.negSucc 14), (458, Int.negSucc 0), (459, 1), (465, Int.negSucc 47), (466, 16), (467, Int.negSucc 47), (468, 8),
  (471, 8), (473, Int.negSucc 47), (474, 16), (475, Int.negSucc 47), (476, 8), (479, 8), (480, Int.negSucc 37), (481, Int.negSucc 37),
  (482, Int.negSucc 15), (483, 36), (484, 34), (485, 34), (486, 12), (487, Int.negSucc 31), (488, 38), (489, 38),
  (490, 16), (491, Int.negSucc 35), (492, Int.negSucc 21), (493, Int.negSucc 21), (495, 20), (497, 2), (499, 2), (500, 21),
  (501, 22), (502, Int.negSucc 0), (508, Int.negSucc 20), (509, Int.negSucc 10), (510, 1), (511, 11), (513, 2), (514, 6),
  (519, Int.negSucc 11), (521, Int.negSucc 1), (522, Int.negSucc 5), (523, Int.negSucc 23), (527, 16), (529, 14), (530, 2), (531, 36),
  (533, Int.negSucc 13), (534, Int.negSucc 11), (535, Int.negSucc 13), (536, 4), (537, 38), (538, Int.negSucc 1), (539, 60), (541, Int.negSucc 5),
  (542, Int.negSucc 11), (543, Int.negSucc 5), (544, 10), (547, Int.negSucc 7), (548, Int.negSucc 9), (553, 14), (554, 14), (555, Int.negSucc 1),
  (556, Int.negSucc 9), (557, Int.negSucc 1), (558, Int.negSucc 1), (561, 12), (562, 12), (563, Int.negSucc 5), (564, 2), (569, 12),
  (570, 6), (572, 2), (576, Int.negSucc 7), (580, 8), (582, 2), (584, Int.negSucc 7), (586, Int.negSucc 1), (588, Int.negSucc 7)
]

def block3 : SparseRow.Row := [
  (590, Int.negSucc 9), (592, Int.negSucc 15), (593, Int.negSucc 6), (594, 12), (595, 12), (596, 1), (598, Int.negSucc 0), (599, Int.negSucc 0),
  (600, 4), (601, 7), (608, 112), (611, 112), (613, Int.negSucc 7), (614, 8), (616, 112), (619, 112),
  (621, Int.negSucc 7), (622, 8), (624, Int.negSucc 15), (626, Int.negSucc 25), (628, Int.negSucc 15), (630, 2), (632, 16), (634, 26),
  (636, 16), (638, Int.negSucc 13), (640, 5), (642, Int.negSucc 4), (644, 5), (646, Int.negSucc 4), (648, 14), (649, 17),
  (650, Int.negSucc 1), (651, Int.negSucc 2), (653, Int.negSucc 16), (654, Int.negSucc 11), (655, 3), (656, Int.negSucc 55), (659, Int.negSucc 55), (660, Int.negSucc 55),
  (661, 8), (662, Int.negSucc 7), (663, Int.negSucc 55), (672, Int.negSucc 1), (675, 2), (676, 10), (678, Int.negSucc 5), (682, 2),
  (683, Int.negSucc 1), (684, 6), (686, Int.negSucc 9), (688, 1), (689, Int.negSucc 4), (690, Int.negSucc 0), (691, 1), (697, Int.negSucc 5),
  (700, 1), (704, Int.negSucc 35), (705, 68), (706, Int.negSucc 59), (707, Int.negSucc 19), (708, Int.negSucc 83), (709, 4), (710, Int.negSucc 19),
  (711, Int.negSucc 107), (712, 20), (713, 12), (714, Int.negSucc 19), (715, 4), (716, Int.negSucc 27), (717, Int.negSucc 51), (718, 36),
  (719, Int.negSucc 51), (720, Int.negSucc 3), (721, Int.negSucc 11), (722, 14), (723, 14), (724, 8), (725, 16), (726, Int.negSucc 17),
  (727, Int.negSucc 9), (728, 24), (729, 16), (730, Int.negSucc 13), (731, 42), (732, 16), (733, 24), (734, Int.negSucc 25),
  (735, Int.negSucc 1), (739, Int.negSucc 5), (740, 1), (743, Int.negSucc 0), (744, Int.negSucc 11), (747, 18), (753, 10), (754, Int.negSucc 9),
  (755, 16), (756, 2), (757, Int.negSucc 1), (758, 2), (761, 10), (762, Int.negSucc 9), (763, 16), (764, 2),
  (765, Int.negSucc 1), (766, 2), (768, Int.negSucc 3), (769, 28), (770, Int.negSucc 7), (771, 12), (772, 28), (773, Int.negSucc 3),
  (774, Int.negSucc 7), (775, 12), (777, 52), (778, 8), (779, 8), (780, Int.negSucc 43), (781, 8), (782, 8),
  (783, 8), (785, 11), (786, 12), (787, Int.negSucc 2), (789, 17), (790, 11), (791, Int.negSucc 3), (793, Int.negSucc 7)
]

def block4 : SparseRow.Row := [
  (794, Int.negSucc 7), (796, Int.negSucc 5), (798, 6), (800, Int.negSucc 15), (801, Int.negSucc 3), (802, Int.negSucc 23), (803, 8), (804, 8),
  (805, Int.negSucc 3), (806, Int.negSucc 11), (807, 20), (808, Int.negSucc 51), (809, Int.negSucc 19), (811, Int.negSucc 67), (812, Int.negSucc 3), (813, Int.negSucc 19),
  (814, 24), (815, Int.negSucc 43), (816, 16), (817, Int.negSucc 19), (818, Int.negSucc 29), (819, Int.negSucc 1), (820, Int.negSucc 11), (821, 8),
  (822, Int.negSucc 1), (823, 26), (824, Int.negSucc 15), (825, 20), (826, 30), (827, 2), (828, 24), (829, Int.negSucc 19),
  (830, Int.negSucc 9), (831, Int.negSucc 37), (836, 12), (837, 17), (839, Int.negSucc 2), (844, 13), (845, 17), (846, Int.negSucc 0),
  (847, Int.negSucc 2), (852, 14), (854, 18), (855, 2), (856, 8), (857, Int.negSucc 7), (859, 8), (860, Int.negSucc 13),
  (862, Int.negSucc 17), (863, Int.negSucc 1), (864, 20), (866, Int.negSucc 17), (867, 22), (868, Int.negSucc 17), (869, Int.negSucc 1), (870, 6),
  (871, Int.negSucc 1), (872, Int.negSucc 19), (874, 18), (875, Int.negSucc 21), (876, 18), (877, Int.negSucc 9), (878, Int.negSucc 5), (879, Int.negSucc 9),
  (880, 5), (881, Int.negSucc 16), (882, Int.negSucc 12), (883, Int.negSucc 14), (884, 47), (885, 51), (886, Int.negSucc 14), (887, 9),
  (888, Int.negSucc 18), (889, 27), (890, 27), (891, 25), (892, 49), (893, 51), (894, Int.negSucc 16), (895, 9),
  (897, Int.negSucc 1), (898, 12), (899, Int.negSucc 9), (900, 22), (901, Int.negSucc 33), (903, 16), (904, Int.negSucc 7), (905, 10),
  (906, Int.negSucc 27), (907, 18), (908, Int.negSucc 21), (909, 34), (910, 2), (911, Int.negSucc 17), (912, 14), (913, Int.negSucc 9),
  (914, 40), (915, 12), (916, Int.negSucc 13), (917, 18), (918, 12), (919, Int.negSucc 15), (920, Int.negSucc 13), (921, 10),
  (922, Int.negSucc 39), (923, Int.negSucc 11), (924, 26), (925, Int.negSucc 29), (927, 28), (928, Int.negSucc 1), (930, 2), (932, Int.negSucc 10),
  (933, Int.negSucc 16), (934, Int.negSucc 0), (935, 3), (941, 17), (942, 12), (943, Int.negSucc 2), (945, 2), (946, 24),
  (950, 12), (953, Int.negSucc 1), (958, Int.negSucc 15), (960, Int.negSucc 15), (962, Int.negSucc 41), (964, 16), (966, 46), (968, 16)
]

def block5 : SparseRow.Row := [
  (970, 42), (972, Int.negSucc 15), (974, Int.negSucc 57), (977, 3), (979, 3), (981, Int.negSucc 4), (983, Int.negSucc 4), (984, 21),
  (985, 34), (986, Int.negSucc 0), (987, 12), (988, 21), (989, 22), (990, Int.negSucc 0), (993, 56), (994, Int.negSucc 55),
  (997, 32), (998, Int.negSucc 31), (1000, 56), (1003, 56), (1004, Int.negSucc 55), (1005, 8), (1006, Int.negSucc 7), (1007, Int.negSucc 55),
  (1009, Int.negSucc 5), (1010, Int.negSucc 23), (1011, 10), (1012, Int.negSucc 11), (1013, 18), (1014, Int.negSucc 9), (1015, Int.negSucc 19), (1016, 24),
  (1017, Int.negSucc 1), (1019, 6), (1020, Int.negSucc 3), (1021, 18), (1022, Int.negSucc 1), (1023, Int.negSucc 19), (1024, Int.negSucc 1), (1025, 12),
  (1026, 12), (1028, Int.negSucc 1), (1029, 12), (1030, 12), (1031, 12), (1032, 4), (1033, 18), (1034, 18),
  (1035, Int.negSucc 5), (1036, Int.negSucc 9), (1037, Int.negSucc 1), (1038, Int.negSucc 1), (1040, Int.negSucc 1), (1042, Int.negSucc 15), (1047, Int.negSucc 5), (1048, Int.negSucc 1),
  (1050, Int.negSucc 9), (1051, 6), (1055, Int.negSucc 5), (1057, 6), (1059, 10), (1061, Int.negSucc 5), (1063, Int.negSucc 7), (1065, 6),
  (1067, 8), (1069, 6), (1076, 8), (1077, 7), (1078, Int.negSucc 3), (1079, Int.negSucc 3), (1084, 7), (1085, 7),
  (1086, Int.negSucc 2), (1087, Int.negSucc 2), (1092, Int.negSucc 111), (1094, 48), (1095, Int.negSucc 175), (1097, 32), (1099, Int.negSucc 31), (1100, 112),
  (1102, Int.negSucc 47), (1103, 176), (1104, 2), (1105, Int.negSucc 5), (1106, Int.negSucc 23), (1107, 4), (1108, 2), (1109, 2),
  (1110, 28), (1112, Int.negSucc 1), (1113, Int.negSucc 1), (1114, Int.negSucc 27), (1116, Int.negSucc 17), (1117, 14), (1118, Int.negSucc 43), (1119, Int.negSucc 15),
  (1120, Int.negSucc 3), (1121, Int.negSucc 6), (1124, 2), (1125, 7), (1126, 2), (1127, 2), (1128, 8), (1130, Int.negSucc 7),
  (1131, Int.negSucc 7), (1132, 6), (1134, Int.negSucc 5), (1135, Int.negSucc 5), (1137, Int.negSucc 1), (1138, 4), (1141, 2), (1146, 14),
  (1150, 18), (1153, Int.negSucc 3), (1154, Int.negSucc 9), (1155, 14), (1157, 4), (1158, 10), (1159, Int.negSucc 13), (1160, Int.negSucc 3),
  (1162, Int.negSucc 19), (1163, Int.negSucc 3), (1164, Int.negSucc 15), (1165, Int.negSucc 11), (1166, Int.negSucc 19), (1167, Int.negSucc 3), (1169, 10), (1171, 2)
]

def block6 : SparseRow.Row := [
  (1173, 10), (1175, 2), (1176, Int.negSucc 3), (1177, 30), (1178, 14), (1179, 12), (1180, Int.negSucc 7), (1181, Int.negSucc 13),
  (1182, Int.negSucc 1), (1185, Int.negSucc 3), (1186, 8), (1187, Int.negSucc 5), (1188, 4), (1190, Int.negSucc 3), (1191, 2), (1192, 4),
  (1193, Int.negSucc 9), (1194, 6), (1195, Int.negSucc 13), (1196, Int.negSucc 5), (1198, Int.negSucc 3), (1200, Int.negSucc 23), (1201, 20), (1202, Int.negSucc 49),
  (1203, Int.negSucc 21), (1204, Int.negSucc 23), (1205, 20), (1206, Int.negSucc 49), (1207, Int.negSucc 21), (1208, 28), (1209, Int.negSucc 31), (1210, 2),
  (1211, 30), (1212, 8), (1213, Int.negSucc 3), (1214, 34), (1215, 6), (1217, 3), (1218, 3), (1219, 3),
  (1221, Int.negSucc 4), (1222, Int.negSucc 4), (1223, Int.negSucc 4), (1224, 6), (1225, 28), (1226, 14), (1227, 12), (1228, 6),
  (1229, 16), (1230, 2), (1234, Int.negSucc 27), (1238, Int.negSucc 15), (1241, 2), (1242, Int.negSucc 3), (1245, Int.negSucc 1), (1248, Int.negSucc 1),
  (1249, Int.negSucc 19), (1251, 10), (1252, Int.negSucc 1), (1253, Int.negSucc 55), (1255, 10), (1256, Int.negSucc 1), (1259, 10), (1260, Int.negSucc 1),
  (1261, Int.negSucc 47), (1263, 10), (1267, 4), (1271, 4), (1273, 8), (1274, 8), (1277, Int.negSucc 5), (1278, Int.negSucc 5),
  (1280, Int.negSucc 19), (1282, Int.negSucc 19), (1284, 4), (1286, 4), (1289, Int.negSucc 15), (1290, 48), (1291, Int.negSucc 63), (1292, 56),
  (1293, Int.negSucc 15), (1294, 104), (1295, Int.negSucc 63), (1297, Int.negSucc 3), (1298, Int.negSucc 19), (1299, 8), (1300, 4), (1301, Int.negSucc 7),
  (1302, Int.negSucc 19), (1303, 8), (1304, 28), (1305, Int.negSucc 27), (1306, 18), (1307, 18), (1308, Int.negSucc 3), (1309, 4),
  (1310, Int.negSucc 9), (1311, Int.negSucc 9), (1312, Int.negSucc 3), (1314, 2), (1318, Int.negSucc 1), (1320, 14), (1321, 38), (1322, 10),
  (1323, 8), (1325, 28), (1327, Int.negSucc 1), (1328, 2), (1329, 6), (1330, 20), (1331, Int.negSucc 3), (1332, 8),
  (1334, 14), (1335, 2), (1336, 6), (1338, 18), (1340, Int.negSucc 5), (1342, Int.negSucc 17), (1344, 24), (1345, Int.negSucc 19),
  (1346, Int.negSucc 9), (1347, Int.negSucc 37), (1348, Int.negSucc 19), (1349, 16), (1350, 6), (1351, 34), (1352, Int.negSucc 19), (1353, 16)
]

def block7 : SparseRow.Row := [
  (1354, 6), (1355, 34), (1356, Int.negSucc 27), (1357, 24), (1358, 14), (1359, 42), (1360, Int.negSucc 4), (1362, 1),
  (1363, Int.negSucc 0), (1364, 5), (1365, 2), (1366, Int.negSucc 0), (1367, 1), (1369, Int.negSucc 7), (1373, Int.negSucc 5), (1377, 14),
  (1378, 18), (1379, Int.negSucc 11), (1380, Int.negSucc 3), (1381, Int.negSucc 9), (1382, Int.negSucc 17), (1383, 8), (1384, Int.negSucc 13), (1385, 14),
  (1387, Int.negSucc 13), (1388, Int.negSucc 17), (1389, 18), (1391, Int.negSucc 17), (1393, 12), (1395, 16), (1397, 12), (1399, Int.negSucc 19),
  (1401, 12), (1403, 36), (1405, 12), (1407, Int.negSucc 11), (1409, Int.negSucc 4), (1410, Int.negSucc 4), (1413, Int.negSucc 4), (1414, Int.negSucc 4),
  (1417, Int.negSucc 13), (1418, Int.negSucc 13), (1419, Int.negSucc 3), (1423, 4), (1424, Int.negSucc 55), (1425, Int.negSucc 7), (1426, 24), (1427, Int.negSucc 79),
  (1428, Int.negSucc 55), (1430, 24), (1431, Int.negSucc 87), (1440, Int.negSucc 1), (1441, Int.negSucc 27), (1443, 10), (1444, 2), (1445, 32),
  (1447, Int.negSucc 9), (1448, Int.negSucc 1), (1451, 10), (1452, 2), (1453, 40), (1455, Int.negSucc 9), (1456, Int.negSucc 5), (1460, 4),
  (1463, 2), (1464, 8), (1467, Int.negSucc 7), (1468, 6), (1471, Int.negSucc 5), (1473, 16), (1474, Int.negSucc 47), (1475, 64),
  (1476, 8), (1477, Int.negSucc 15), (1478, 56), (1479, Int.negSucc 63), (1480, 28), (1482, 28), (1484, 36), (1486, 36),
  (1488, Int.negSucc 15), (1489, 14), (1490, Int.negSucc 39), (1491, Int.negSucc 9), (1493, 2), (1494, 2), (1495, Int.negSucc 3), (1496, 16),
  (1497, Int.negSucc 13), (1498, 40), (1499, 10), (1500, Int.negSucc 11), (1501, Int.negSucc 1), (1502, Int.negSucc 13), (1503, 4), (1504, 8),
  (1505, Int.negSucc 15), (1506, Int.negSucc 15), (1507, Int.negSucc 13), (1508, 50), (1509, 54), (1510, Int.negSucc 17), (1511, 12), (1512, 14),
  (1513, Int.negSucc 21), (1514, Int.negSucc 21), (1515, Int.negSucc 19), (1516, Int.negSucc 39), (1517, Int.negSucc 41), (1518, 8), (1523, Int.negSucc 3), (1524, Int.negSucc 1),
  (1526, Int.negSucc 15), (1527, 2), (1530, Int.negSucc 7), (1531, Int.negSucc 11), (1532, 2), (1534, 18), (1536, 16), (1537, 8),
  (1538, Int.negSucc 5), (1539, 34), (1540, Int.negSucc 11), (1541, Int.negSucc 3), (1542, 2), (1543, Int.negSucc 29), (1544, Int.negSucc 11), (1545, Int.negSucc 3)
]

def block8 : SparseRow.Row := [
  (1546, 2), (1547, Int.negSucc 29), (1548, Int.negSucc 19), (1549, Int.negSucc 11), (1550, 10), (1551, Int.negSucc 37), (1552, 5), (1554, Int.negSucc 0),
  (1555, 1), (1556, 5), (1558, Int.negSucc 0), (1559, 1), (1561, 8), (1565, Int.negSucc 5), (1568, Int.negSucc 9), (1569, 10),
  (1570, Int.negSucc 9), (1572, 2), (1573, Int.negSucc 1), (1574, 2), (1577, 10), (1578, Int.negSucc 9), (1579, 16), (1580, 28),
  (1581, Int.negSucc 17), (1582, 18), (1583, 16), (1584, 16), (1585, Int.negSucc 11), (1586, 20), (1588, Int.negSucc 15), (1589, 12),
  (1590, Int.negSucc 19), (1592, Int.negSucc 15), (1593, Int.negSucc 11), (1594, Int.negSucc 19), (1595, Int.negSucc 27), (1596, 16), (1597, 12), (1598, 32),
  (1599, Int.negSucc 7), (1600, Int.negSucc 3), (1601, Int.negSucc 0), (1603, 3), (1605, Int.negSucc 4), (1607, Int.negSucc 4), (1609, Int.negSucc 0), (1610, Int.negSucc 0),
  (1611, 4), (1612, 22), (1613, 15), (1615, Int.negSucc 6), (1617, 56), (1618, Int.negSucc 19), (1619, Int.negSucc 39), (1621, 32),
  (1622, Int.negSucc 23), (1623, Int.negSucc 3), (1624, 56), (1625, 12), (1626, Int.negSucc 31), (1627, 80), (1628, Int.negSucc 55), (1629, Int.negSucc 11),
  (1631, Int.negSucc 47), (1633, Int.negSucc 3), (1634, Int.negSucc 9), (1635, 14), (1637, Int.negSucc 3), (1638, Int.negSucc 5), (1639, 10), (1640, 20),
  (1641, 24), (1642, 12), (1643, Int.negSucc 35), (1644, Int.negSucc 11), (1645, Int.negSucc 15), (1646, 12), (1647, 12), (1650, Int.negSucc 1),
  (1654, Int.negSucc 1), (1656, Int.negSucc 17), (1657, Int.negSucc 41), (1658, Int.negSucc 13), (1659, Int.negSucc 11), (1660, 2), (1661, 30), (1662, 2),
  (1665, Int.negSucc 5), (1666, 2), (1667, 4), (1668, Int.negSucc 5), (1670, Int.negSucc 3), (1671, Int.negSucc 1), (1672, Int.negSucc 3), (1674, 4),
  (1676, 4), (1678, Int.negSucc 3), (1680, 30), (1681, Int.negSucc 33), (1682, 4), (1683, 32), (1684, Int.negSucc 5), (1685, 2),
  (1686, Int.negSucc 31), (1687, Int.negSucc 3), (1688, 50), (1689, Int.negSucc 53), (1690, 24), (1691, 52), (1692, 2), (1693, Int.negSucc 5),
  (1694, Int.negSucc 23), (1695, 4), (1699, 4), (1701, 1), (1702, 1), (1705, 6), (1706, 6), (1707, 4),
  (1714, 14), (1717, 2), (1722, 2), (1725, 2), (1728, Int.negSucc 0), (1729, Int.negSucc 25), (1731, 5), (1732, Int.negSucc 0)
]

def block9 : SparseRow.Row := [
  (1733, Int.negSucc 25), (1735, 5), (1736, Int.negSucc 0), (1739, 5), (1740, 1), (1741, 18), (1743, Int.negSucc 4), (1748, 6),
  (1749, 31), (1750, 17), (1751, 15), (1756, 6), (1757, 32), (1758, 18), (1759, 16), (1765, Int.negSucc 31),
  (1766, 96), (1767, Int.negSucc 127), (1768, 32), (1770, 32), (1773, 32), (1774, Int.negSucc 95), (1775, 128), (1777, Int.negSucc 25),
  (1778, 1), (1779, Int.negSucc 14), (1781, Int.negSucc 37), (1782, Int.negSucc 0), (1783, 27), (1786, 1), (1787, Int.negSucc 16), (1789, 30),
  (1790, 1), (1791, Int.negSucc 34), (1793, Int.negSucc 0), (1794, Int.negSucc 0), (1795, Int.negSucc 0), (1796, Int.negSucc 0), (1797, 2), (1801, Int.negSucc 0),
  (1802, Int.negSucc 0), (1803, Int.negSucc 0), (1804, 12), (1805, 22), (1806, 2), (1808, 132), (1809, Int.negSucc 107), (1810, 92),
  (1811, 108), (1812, Int.negSucc 27), (1813, Int.negSucc 91), (1814, Int.negSucc 155), (1815, 260), (1816, 116), (1817, Int.negSucc 123), (1818, 76),
  (1819, 124), (1820, 36), (1821, 84), (1822, 164), (1823, Int.negSucc 251), (1824, Int.negSucc 0), (1825, 11), (1827, 5),
  (1828, Int.negSucc 0), (1829, 7), (1831, 5), (1832, 1), (1833, Int.negSucc 12), (1835, Int.negSucc 4), (1836, Int.negSucc 0), (1837, 3),
  (1839, 5), (1840, Int.negSucc 1), (1845, Int.negSucc 13), (1852, Int.negSucc 10), (1853, 14), (1857, 32), (1858, Int.negSucc 95), (1859, 128),
  (1860, Int.negSucc 47), (1862, Int.negSucc 47), (1864, Int.negSucc 95), (1865, Int.negSucc 31), (1867, Int.negSucc 127), (1868, 64), (1870, 64), (1872, Int.negSucc 7),
  (1874, 8), (1875, Int.negSucc 11), (1876, 8), (1878, Int.negSucc 7), (1879, 12), (1880, 12), (1881, Int.negSucc 31), (1882, Int.negSucc 7),
  (1883, Int.negSucc 7), (1885, Int.negSucc 3), (1886, 8), (1887, 8), (1888, Int.negSucc 28), (1890, 1), (1891, 24), (1892, 21),
  (1895, Int.negSucc 20), (1896, 8), (1899, Int.negSucc 7), (1901, Int.negSucc 5), (1903, Int.negSucc 5), (1904, Int.negSucc 35), (1905, 20), (1906, Int.negSucc 71),
  (1907, 52), (1908, 36), (1909, Int.negSucc 19), (1910, 28), (1911, Int.negSucc 7), (1912, 24), (1913, 4), (1914, 48),
  (1915, Int.negSucc 23), (1916, 40), (1917, Int.negSucc 3), (1918, Int.negSucc 15), (1919, 56), (1921, Int.negSucc 3), (1922, Int.negSucc 13), (1923, 14)
]

def block10 : SparseRow.Row := [
  (1924, 36), (1925, Int.negSucc 39), (1926, Int.negSucc 49), (1927, Int.negSucc 21), (1928, Int.negSucc 19), (1929, 16), (1930, 6), (1931, 34),
  (1932, 28), (1933, Int.negSucc 31), (1934, Int.negSucc 41), (1935, Int.negSucc 13), (1937, 12), (1938, 12), (1939, 4), (1941, 1),
  (1942, 1), (1945, Int.negSucc 23), (1946, Int.negSucc 23), (1947, Int.negSucc 3), (1953, 14), (1954, 18), (1955, Int.negSucc 11), (1956, 2),
  (1957, Int.negSucc 1), (1959, 2), (1961, 14), (1962, 18), (1963, Int.negSucc 11), (1964, 2), (1965, Int.negSucc 1), (1967, 2),
  (1969, 12), (1971, 8), (1973, Int.negSucc 11), (1975, Int.negSucc 3), (1977, 12), (1979, 36), (1981, Int.negSucc 11), (1983, 4),
  (1984, 3), (1987, Int.negSucc 2), (1988, Int.negSucc 4), (1991, 5), (1992, Int.negSucc 5), (1996, Int.negSucc 17), (1999, 12), (2001, Int.negSucc 55),
  (2003, 56), (2005, Int.negSucc 31), (2007, 32), (2008, Int.negSucc 55), (2009, Int.negSucc 7), (2010, 24), (2011, Int.negSucc 79), (2012, 56),
  (2014, Int.negSucc 23), (2015, 88), (2016, 13), (2017, Int.negSucc 0), (2018, Int.negSucc 3), (2019, 1), (2020, 9), (2021, Int.negSucc 0),
  (2022, Int.negSucc 3), (2023, 1), (2024, Int.negSucc 14), (2025, 1), (2026, 4), (2027, Int.negSucc 0), (2028, 5), (2029, Int.negSucc 0),
  (2030, Int.negSucc 3), (2031, 1), (2032, Int.negSucc 5), (2033, 14), (2036, 1), (2041, 14), (2048, 56), (2051, 56),
  (2053, Int.negSucc 47), (2054, 16), (2055, Int.negSucc 47), (2056, 8), (2059, 8), (2061, Int.negSucc 47), (2062, 16), (2063, Int.negSucc 47),
  (2064, Int.negSucc 11), (2066, Int.negSucc 9), (2067, 2), (2068, 4), (2070, 4), (2072, 14), (2074, Int.negSucc 11), (2075, 2),
  (2076, Int.negSucc 11), (2078, Int.negSucc 11), (2081, Int.negSucc 2), (2088, 14), (2089, 35), (2090, 13), (2091, 11), (2093, Int.negSucc 0),
  (2094, Int.negSucc 0), (2095, Int.negSucc 0), (2096, Int.negSucc 87), (2097, Int.negSucc 47), (2098, 32), (2099, Int.negSucc 111), (2100, Int.negSucc 31), (2101, 16),
  (2102, Int.negSucc 7), (2103, Int.negSucc 15), (2104, Int.negSucc 103), (2105, Int.negSucc 31), (2106, 16), (2107, Int.negSucc 127), (2108, 40), (2109, Int.negSucc 7),
  (2111, 24), (2112, 40), (2113, 32), (2114, Int.negSucc 29), (2115, 58), (2116, 32), (2117, 24), (2118, Int.negSucc 21)
]

def block11 : SparseRow.Row := [
  (2119, 50), (2120, Int.negSucc 43), (2121, Int.negSucc 35), (2122, 34), (2123, Int.negSucc 61), (2124, 24), (2125, 16), (2126, Int.negSucc 13),
  (2127, 42), (2128, Int.negSucc 4), (2132, Int.negSucc 4), (2137, Int.negSucc 13), (2140, Int.negSucc 13), (2141, 14), (2144, 10), (2147, 16),
  (2148, 14), (2149, Int.negSucc 3), (2150, 4), (2151, 16), (2160, Int.negSucc 5), (2161, Int.negSucc 5), (2162, Int.negSucc 27), (2163, 8),
  (2164, Int.negSucc 5), (2165, Int.negSucc 5), (2166, Int.negSucc 27), (2167, 8), (2168, 46), (2169, 46), (2170, 24), (2171, Int.negSucc 43),
  (2172, Int.negSucc 9), (2173, Int.negSucc 9), (2174, 12), (2175, 8), (2177, 5), (2178, 5), (2179, 5), (2181, 5),
  (2182, 5), (2183, 5), (2184, 6), (2185, 30), (2186, 16), (2187, 14), (2188, Int.negSucc 5), (2189, Int.negSucc 15),
  (2190, Int.negSucc 1), (2193, Int.negSucc 1), (2194, Int.negSucc 5), (2197, Int.negSucc 1), (2198, Int.negSucc 5), (2199, 4), (2208, 26), (2209, 2),
  (2210, 8), (2211, Int.negSucc 1), (2212, Int.negSucc 1), (2213, 2), (2214, 8), (2215, Int.negSucc 1), (2216, Int.negSucc 25), (2217, Int.negSucc 1),
  (2218, Int.negSucc 7), (2219, 2), (2220, 14), (2221, Int.negSucc 1), (2222, Int.negSucc 7), (2223, 2), (2225, 17), (2226, 12),
  (2227, Int.negSucc 2), (2229, 17), (2230, 12), (2231, Int.negSucc 2), (2232, 8), (2234, Int.negSucc 7), (2236, Int.negSucc 5), (2238, 6),
  (2240, Int.negSucc 19), (2243, Int.negSucc 19), (2244, 4), (2247, 4), (2249, Int.negSucc 23), (2250, 8), (2251, Int.negSucc 23), (2252, 56),
  (2253, Int.negSucc 23), (2254, 8), (2255, 32), (2257, Int.negSucc 15), (2258, Int.negSucc 0), (2259, Int.negSucc 26), (2262, 1), (2263, 15),
  (2265, 18), (2266, 1), (2267, 25), (2269, 4), (2270, 1), (2271, 19), (2272, Int.negSucc 0), (2278, Int.negSucc 0),
  (2279, 1), (2280, Int.negSucc 0), (2284, Int.negSucc 8), (2285, 8), (2288, 112), (2290, Int.negSucc 15), (2291, 168), (2292, Int.negSucc 7),
  (2293, Int.negSucc 15), (2294, Int.negSucc 47), (2295, 16), (2296, Int.negSucc 127), (2297, Int.negSucc 79), (2299, Int.negSucc 87), (2300, 48), (2301, 40),
  (2302, 8), (2303, Int.negSucc 39)
]

end Binding3

end Brent.Paper2.ActualJacobianKernel
