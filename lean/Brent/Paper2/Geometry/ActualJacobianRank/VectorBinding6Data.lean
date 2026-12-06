import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding6

def block0 : SparseRow.Row := [
  (0, 20), (1, 4), (2, 46), (3, 6), (4, Int.negSucc 11), (5, 36), (6, 78), (7, 38),
  (8, Int.negSucc 3), (9, Int.negSucc 19), (10, Int.negSucc 61), (11, Int.negSucc 21), (12, 32), (13, Int.negSucc 7), (14, 34), (15, Int.negSucc 5),
  (16, 15), (20, Int.negSucc 0), (24, Int.negSucc 5), (25, 6), (29, 6), (32, 16), (33, Int.negSucc 15), (35, 16),
  (36, 28), (37, Int.negSucc 27), (39, 28), (40, 10), (41, 12), (42, Int.negSucc 33), (43, 2), (44, Int.negSucc 21),
  (46, 34), (47, Int.negSucc 13), (48, 90), (49, Int.negSucc 9), (50, 20), (51, 10), (52, Int.negSucc 77), (53, 10),
  (54, Int.negSucc 19), (55, Int.negSucc 9), (56, Int.negSucc 53), (57, 10), (58, Int.negSucc 19), (59, Int.negSucc 9), (60, 94), (61, Int.negSucc 9),
  (62, 20), (63, 10), (64, 19), (65, 30), (66, 3), (67, 18), (68, Int.negSucc 18), (69, Int.negSucc 11),
  (70, Int.negSucc 2), (73, 10), (75, 10), (77, 18), (79, 18), (81, Int.negSucc 15), (82, 24), (83, Int.negSucc 15),
  (84, Int.negSucc 23), (85, 16), (86, Int.negSucc 23), (87, Int.negSucc 7), (88, 68), (91, 68), (92, 28), (95, 28),
  (96, 10), (98, Int.negSucc 37), (100, Int.negSucc 9), (102, 44), (104, Int.negSucc 9), (106, 66), (108, Int.negSucc 9), (110, 66),
  (112, 1), (114, 5), (115, Int.negSucc 4), (117, Int.negSucc 2), (120, 1), (121, Int.negSucc 29), (122, 5), (123, Int.negSucc 4),
  (129, 136), (130, Int.negSucc 135), (132, Int.negSucc 47), (133, Int.negSucc 15), (135, Int.negSucc 63), (137, 40), (138, Int.negSucc 39), (140, Int.negSucc 47),
  (141, Int.negSucc 47), (142, 32), (143, Int.negSucc 63), (144, 20), (145, Int.negSucc 35), (147, Int.negSucc 7), (148, 20), (149, Int.negSucc 35),
  (150, Int.negSucc 39), (151, 48), (152, Int.negSucc 19), (153, Int.negSucc 35), (154, 36), (155, Int.negSucc 47), (156, Int.negSucc 19), (157, Int.negSucc 35),
  (158, 72), (159, 4), (160, 5), (161, 10), (162, 5), (164, Int.negSucc 2), (165, 2), (166, 5),
  (168, 5), (169, Int.negSucc 12), (170, Int.negSucc 14), (171, 7), (172, 20), (173, 12), (175, Int.negSucc 1), (176, 24)
]

def block1 : SparseRow.Row := [
  (178, Int.negSucc 13), (179, 42), (180, 24), (181, Int.negSucc 15), (182, Int.negSucc 9), (183, 54), (186, Int.negSucc 41), (187, 54),
  (190, 14), (191, Int.negSucc 1), (192, Int.negSucc 15), (193, 4), (194, Int.negSucc 5), (195, Int.negSucc 9), (196, 4), (197, Int.negSucc 15),
  (198, Int.negSucc 5), (199, 22), (200, Int.negSucc 63), (201, Int.negSucc 43), (202, Int.negSucc 53), (203, 38), (204, Int.negSucc 39), (205, Int.negSucc 19),
  (206, Int.negSucc 29), (207, 14), (208, Int.negSucc 3), (209, 23), (210, 10), (211, 6), (213, 23), (214, 6),
  (215, 2), (216, Int.negSucc 9), (218, 10), (219, 10), (220, 18), (222, Int.negSucc 17), (223, Int.negSucc 17), (227, Int.negSucc 1),
  (231, Int.negSucc 5), (233, 10), (234, Int.negSucc 13), (237, 10), (238, Int.negSucc 13), (239, 36), (240, Int.negSucc 13), (241, 38),
  (242, Int.negSucc 39), (244, 2), (245, Int.negSucc 49), (246, 52), (247, Int.negSucc 11), (248, Int.negSucc 21), (249, Int.negSucc 73), (250, 76),
  (251, Int.negSucc 35), (252, Int.negSucc 17), (253, 34), (254, Int.negSucc 35), (255, Int.negSucc 3), (260, 19), (261, 15), (262, 3),
  (263, 3), (268, 19), (269, 12), (270, 3), (276, Int.negSucc 1), (278, 4), (279, 28), (280, 44),
  (281, Int.negSucc 43), (282, 44), (284, 2), (286, Int.negSucc 3), (287, Int.negSucc 27), (289, Int.negSucc 17), (291, 10), (293, 18),
  (295, Int.negSucc 3), (297, 18), (299, 18), (301, 18), (303, 18), (305, Int.negSucc 9), (308, 1), (310, 5),
  (311, Int.negSucc 4), (316, Int.negSucc 0), (317, Int.negSucc 8), (318, Int.negSucc 4), (319, 5), (320, Int.negSucc 47), (321, 80), (322, 64),
  (323, Int.negSucc 175), (325, 176), (327, Int.negSucc 175), (328, 48), (330, Int.negSucc 63), (331, 96), (333, Int.negSucc 95), (335, 96),
  (336, 12), (337, 32), (338, 22), (339, Int.negSucc 37), (340, Int.negSucc 23), (341, Int.negSucc 43), (342, Int.negSucc 33), (343, 50),
  (344, 12), (345, 32), (346, 22), (347, Int.negSucc 37), (348, 20), (350, 10), (351, 6), (352, 30),
  (354, 2), (355, Int.negSucc 25), (356, Int.negSucc 2), (359, 3), (362, 2), (363, 4), (371, 34), (373, 10)
]

def block2 : SparseRow.Row := [
  (374, Int.negSucc 13), (379, 10), (381, 10), (382, Int.negSucc 13), (383, Int.negSucc 7), (385, Int.negSucc 7), (386, Int.negSucc 39), (389, 8),
  (390, 40), (392, 8), (394, 66), (395, 58), (396, 8), (398, 54), (399, 46), (401, 10),
  (403, Int.negSucc 5), (405, 26), (407, 6), (409, 22), (410, Int.negSucc 1), (411, 4), (412, 6), (413, 40),
  (415, 6), (417, Int.negSucc 5), (418, 50), (419, Int.negSucc 1), (420, Int.negSucc 3), (421, 10), (422, Int.negSucc 45), (423, Int.negSucc 9),
  (424, Int.negSucc 39), (425, 24), (427, Int.negSucc 33), (428, Int.negSucc 5), (429, Int.negSucc 9), (430, 14), (433, 5), (434, Int.negSucc 9),
  (435, Int.negSucc 4), (436, Int.negSucc 3), (437, 5), (438, Int.negSucc 9), (439, Int.negSucc 4), (440, 44), (441, 5), (442, Int.negSucc 9),
  (443, Int.negSucc 4), (444, Int.negSucc 21), (445, Int.negSucc 4), (446, 10), (447, 5), (448, Int.negSucc 5), (449, Int.negSucc 14), (450, Int.negSucc 24),
  (451, Int.negSucc 18), (453, Int.negSucc 6), (454, Int.negSucc 6), (455, Int.negSucc 6), (456, 6), (457, 27), (458, 37), (459, 31),
  (465, 32), (466, Int.negSucc 47), (467, 32), (468, Int.negSucc 39), (471, Int.negSucc 39), (472, Int.negSucc 143), (473, 32), (474, Int.negSucc 47),
  (475, Int.negSucc 111), (476, Int.negSucc 39), (479, Int.negSucc 39), (480, 6), (481, Int.negSucc 13), (482, Int.negSucc 3), (483, 20), (484, 6),
  (485, 26), (486, 16), (487, Int.negSucc 31), (488, 30), (489, 50), (490, 40), (491, Int.negSucc 55), (492, 10),
  (493, Int.negSucc 9), (495, 16), (497, Int.negSucc 9), (499, Int.negSucc 9), (500, 19), (501, 12), (502, 3), (508, Int.negSucc 18),
  (509, Int.negSucc 20), (510, Int.negSucc 2), (511, Int.negSucc 8), (513, Int.negSucc 9), (514, 14), (519, Int.negSucc 43), (521, 10), (522, Int.negSucc 13),
  (523, Int.negSucc 19), (527, 24), (529, 50), (530, Int.negSucc 13), (531, 32), (533, Int.negSucc 37), (534, 60), (535, Int.negSucc 37),
  (536, Int.negSucc 19), (537, 70), (538, 6), (539, 52), (541, 6), (542, 60), (543, 6), (544, 2),
  (547, Int.negSucc 7), (548, 2), (549, 4), (552, Int.negSucc 3), (553, Int.negSucc 21), (554, Int.negSucc 21), (555, 10), (556, Int.negSucc 5)
]

def block3 : SparseRow.Row := [
  (557, 2), (558, 6), (561, Int.negSucc 11), (562, 32), (563, 6), (564, Int.negSucc 9), (567, Int.negSucc 3), (568, Int.negSucc 35),
  (569, 24), (570, 2), (572, Int.negSucc 9), (574, Int.negSucc 3), (576, Int.negSucc 9), (580, 10), (582, Int.negSucc 5), (584, Int.negSucc 9),
  (586, Int.negSucc 23), (588, Int.negSucc 9), (590, Int.negSucc 11), (592, 36), (593, Int.negSucc 22), (594, Int.negSucc 41), (595, Int.negSucc 37), (596, Int.negSucc 6),
  (598, 7), (599, 7), (600, Int.negSucc 23), (601, 23), (602, 30), (603, 26), (608, 48), (610, 16),
  (611, 64), (613, 40), (614, Int.negSucc 39), (616, 48), (617, 144), (618, Int.negSucc 127), (619, 64), (621, 40),
  (622, Int.negSucc 39), (624, Int.negSucc 19), (626, 30), (628, Int.negSucc 19), (630, 90), (632, 20), (634, Int.negSucc 65), (636, 20),
  (638, Int.negSucc 121), (640, 5), (642, Int.negSucc 4), (644, 5), (646, Int.negSucc 4), (648, Int.negSucc 19), (649, 7), (650, 30),
  (651, Int.negSucc 6), (653, Int.negSucc 6), (654, Int.negSucc 9), (655, 7), (656, Int.negSucc 23), (658, Int.negSucc 7), (659, Int.negSucc 31), (660, Int.negSucc 23),
  (661, Int.negSucc 23), (662, 16), (663, Int.negSucc 31), (672, Int.negSucc 29), (675, Int.negSucc 9), (676, 6), (678, Int.negSucc 25), (680, 22),
  (682, Int.negSucc 27), (683, 10), (684, Int.negSucc 15), (686, Int.negSucc 47), (688, Int.negSucc 8), (689, 19), (690, 5), (691, Int.negSucc 4),
  (692, Int.negSucc 1), (697, 4), (700, Int.negSucc 4), (704, 100), (705, 60), (706, Int.negSucc 35), (707, 100), (708, Int.negSucc 187),
  (709, 92), (710, Int.negSucc 91), (711, Int.negSucc 195), (712, Int.negSucc 51), (713, 68), (714, Int.negSucc 91), (715, Int.negSucc 51), (716, Int.negSucc 67),
  (717, Int.negSucc 59), (718, 28), (719, Int.negSucc 43), (720, 24), (721, 76), (722, Int.negSucc 77), (723, 38), (724, Int.negSucc 35),
  (725, Int.negSucc 87), (726, 90), (727, Int.negSucc 49), (728, 24), (729, 76), (730, Int.negSucc 77), (731, 38), (732, 8),
  (733, Int.negSucc 43), (734, 46), (735, Int.negSucc 5), (738, 2), (739, 4), (740, Int.negSucc 6), (743, 7), (744, 12),
  (746, Int.negSucc 1), (747, Int.negSucc 15), (753, Int.negSucc 1), (754, 6), (755, 28), (756, Int.negSucc 9), (757, 10), (758, Int.negSucc 9)
]

def block4 : SparseRow.Row := [
  (760, Int.negSucc 35), (761, 34), (762, Int.negSucc 29), (763, 28), (764, Int.negSucc 9), (765, 10), (766, Int.negSucc 9), (768, Int.negSucc 63),
  (769, Int.negSucc 7), (770, Int.negSucc 23), (771, Int.negSucc 3), (772, Int.negSucc 23), (773, Int.negSucc 63), (774, Int.negSucc 23), (775, Int.negSucc 3), (776, 48),
  (777, 12), (778, 16), (779, 16), (780, 12), (781, Int.negSucc 39), (782, 16), (783, 16), (785, 9),
  (786, 6), (787, Int.negSucc 6), (789, 7), (790, 15), (791, Int.negSucc 1), (793, Int.negSucc 9), (794, Int.negSucc 9), (796, Int.negSucc 17),
  (798, 18), (800, Int.negSucc 23), (801, 20), (802, Int.negSucc 87), (803, 72), (804, Int.negSucc 31), (805, 20), (806, Int.negSucc 99),
  (807, 76), (808, Int.negSucc 35), (809, Int.negSucc 3), (811, Int.negSucc 51), (812, 76), (813, Int.negSucc 3), (814, 56), (815, 4),
  (816, 12), (817, 12), (818, 54), (819, 14), (820, Int.negSucc 47), (821, 72), (822, 114), (823, 74),
  (824, 24), (825, Int.negSucc 47), (826, Int.negSucc 89), (827, Int.negSucc 49), (828, 80), (829, Int.negSucc 103), (830, Int.negSucc 145), (831, Int.negSucc 105),
  (836, 10), (837, 7), (839, Int.negSucc 6), (844, 7), (845, 7), (846, 3), (847, Int.negSucc 6), (852, Int.negSucc 21),
  (854, 34), (855, Int.negSucc 13), (856, 44), (857, Int.negSucc 43), (859, 44), (860, 22), (862, Int.negSucc 33), (863, 14),
  (866, Int.negSucc 13), (867, Int.negSucc 17), (868, 2), (869, 10), (870, 58), (871, 10), (873, Int.negSucc 35), (874, 14),
  (875, Int.negSucc 17), (876, 6), (877, Int.negSucc 33), (878, Int.negSucc 65), (879, Int.negSucc 33), (880, 41), (881, Int.negSucc 44), (882, Int.negSucc 52),
  (883, Int.negSucc 38), (884, 83), (885, 55), (886, Int.negSucc 50), (887, 29), (888, Int.negSucc 26), (889, 35), (890, 31),
  (891, 37), (892, 77), (893, 55), (894, Int.negSucc 44), (895, 29), (897, 10), (898, 40), (899, Int.negSucc 45),
  (900, 74), (901, Int.negSucc 61), (903, 36), (904, Int.negSucc 43), (905, 34), (906, Int.negSucc 71), (907, 34), (908, Int.negSucc 73),
  (909, 62), (910, Int.negSucc 9), (911, Int.negSucc 25), (912, 38), (913, Int.negSucc 45), (915, 40), (916, Int.negSucc 21), (917, 14)
]

def block5 : SparseRow.Row := [
  (918, Int.negSucc 59), (919, Int.negSucc 19), (920, Int.negSucc 1), (921, 10), (922, 36), (923, Int.negSucc 3), (924, 54), (925, Int.negSucc 45),
  (926, 92), (927, 52), (928, 10), (930, Int.negSucc 9), (932, 9), (933, Int.negSucc 6), (934, Int.negSucc 18), (935, 7),
  (941, 7), (942, 10), (943, Int.negSucc 6), (945, Int.negSucc 9), (946, 20), (947, 4), (950, 44), (953, 10),
  (955, Int.negSucc 3), (958, Int.negSucc 23), (960, Int.negSucc 19), (962, 6), (964, 20), (966, Int.negSucc 17), (968, 20), (970, Int.negSucc 41),
  (972, Int.negSucc 19), (974, 2), (977, 15), (979, 15), (981, Int.negSucc 0), (983, Int.negSucc 0), (984, 19), (985, 6),
  (986, 3), (987, Int.negSucc 5), (988, 19), (989, 12), (990, 3), (993, 32), (994, Int.negSucc 31), (997, 56),
  (998, Int.negSucc 55), (1000, 24), (1002, 8), (1003, 32), (1004, Int.negSucc 23), (1005, Int.negSucc 23), (1006, 16), (1007, Int.negSucc 31),
  (1009, 34), (1010, 24), (1011, Int.negSucc 53), (1012, Int.negSucc 43), (1013, 6), (1014, Int.negSucc 49), (1016, 20), (1017, 14),
  (1018, 44), (1019, Int.negSucc 33), (1021, 6), (1022, Int.negSucc 5), (1024, 18), (1027, Int.negSucc 11), (1028, 14), (1029, Int.negSucc 11),
  (1030, Int.negSucc 7), (1031, Int.negSucc 15), (1032, Int.negSucc 11), (1033, Int.negSucc 29), (1034, Int.negSucc 29), (1035, 18), (1036, Int.negSucc 5), (1037, 2),
  (1038, 6), (1040, 10), (1042, Int.negSucc 11), (1043, Int.negSucc 15), (1047, Int.negSucc 21), (1048, 10), (1050, Int.negSucc 17), (1051, 14),
  (1054, 4), (1055, Int.negSucc 17), (1057, 18), (1059, 12), (1061, Int.negSucc 17), (1063, Int.negSucc 17), (1065, 18), (1067, Int.negSucc 11),
  (1069, 18), (1076, Int.negSucc 9), (1077, 23), (1078, 16), (1079, 12), (1084, Int.negSucc 6), (1085, 23), (1086, 13),
  (1087, 9), (1092, Int.negSucc 47), (1094, 64), (1095, Int.negSucc 95), (1097, 176), (1099, Int.negSucc 175), (1100, 48), (1102, Int.negSucc 63),
  (1103, 96), (1104, 2), (1105, 6), (1106, 40), (1108, Int.negSucc 13), (1109, 6), (1110, Int.negSucc 51), (1111, Int.negSucc 11),
  (1112, Int.negSucc 45), (1113, 54), (1114, Int.negSucc 7), (1115, Int.negSucc 47), (1116, Int.negSucc 21), (1117, 30), (1118, 16), (1119, Int.negSucc 23)
]

def block6 : SparseRow.Row := [
  (1120, Int.negSucc 5), (1121, Int.negSucc 22), (1123, 4), (1124, 24), (1125, 23), (1126, Int.negSucc 17), (1127, Int.negSucc 21), (1128, 10),
  (1130, Int.negSucc 9), (1131, Int.negSucc 9), (1132, 18), (1134, Int.negSucc 17), (1135, Int.negSucc 17), (1137, 10), (1138, Int.negSucc 11), (1139, Int.negSucc 3),
  (1141, Int.negSucc 9), (1143, 4), (1146, 34), (1150, 14), (1153, 36), (1154, Int.negSucc 1), (1155, Int.negSucc 33), (1157, Int.negSucc 35),
  (1158, 2), (1159, 34), (1160, Int.negSucc 31), (1161, Int.negSucc 39), (1162, 36), (1163, Int.negSucc 23), (1164, Int.negSucc 19), (1165, Int.negSucc 27),
  (1166, 36), (1167, Int.negSucc 23), (1169, Int.negSucc 9), (1171, Int.negSucc 5), (1173, Int.negSucc 17), (1175, Int.negSucc 5), (1176, 20), (1177, 2),
  (1178, Int.negSucc 21), (1179, Int.negSucc 15), (1180, Int.negSucc 11), (1181, Int.negSucc 33), (1182, 6), (1185, Int.negSucc 3), (1186, 4), (1187, 2),
  (1188, 4), (1191, Int.negSucc 5), (1192, 40), (1193, Int.negSucc 33), (1194, 34), (1195, Int.negSucc 21), (1196, 6), (1198, Int.negSucc 7),
  (1200, Int.negSucc 59), (1201, 68), (1202, Int.negSucc 21), (1203, Int.negSucc 61), (1204, Int.negSucc 67), (1205, 76), (1206, Int.negSucc 29), (1207, Int.negSucc 69),
  (1208, 28), (1209, Int.negSucc 19), (1210, 66), (1211, 26), (1212, 16), (1213, Int.negSucc 23), (1214, Int.negSucc 21), (1215, 18),
  (1217, 15), (1218, 15), (1219, 15), (1221, Int.negSucc 0), (1222, Int.negSucc 0), (1223, Int.negSucc 0), (1224, Int.negSucc 5), (1225, Int.negSucc 1),
  (1226, Int.negSucc 11), (1227, Int.negSucc 5), (1228, Int.negSucc 5), (1229, 4), (1230, Int.negSucc 5), (1234, Int.negSucc 15), (1238, Int.negSucc 27), (1241, Int.negSucc 9),
  (1242, 12), (1243, 4), (1245, 10), (1247, Int.negSucc 3), (1248, 10), (1249, Int.negSucc 43), (1250, Int.negSucc 3), (1251, 6),
  (1252, 10), (1253, Int.negSucc 79), (1254, Int.negSucc 3), (1255, 6), (1256, 10), (1257, Int.negSucc 3), (1258, Int.negSucc 3), (1259, 6),
  (1260, 10), (1261, Int.negSucc 35), (1262, Int.negSucc 3), (1263, 6), (1266, Int.negSucc 1), (1267, 2), (1269, Int.negSucc 3), (1270, Int.negSucc 5),
  (1271, 2), (1273, 10), (1274, 10), (1277, Int.negSucc 17), (1278, Int.negSucc 17), (1280, Int.negSucc 3), (1282, Int.negSucc 3), (1284, Int.negSucc 11),
  (1286, Int.negSucc 11), (1289, Int.negSucc 23), (1290, 40), (1291, Int.negSucc 63), (1292, 72), (1293, Int.negSucc 23), (1294, 112), (1295, Int.negSucc 63)
]

def block7 : SparseRow.Row := [
  (1296, Int.negSucc 15), (1297, 24), (1298, 44), (1299, 4), (1300, Int.negSucc 35), (1301, 44), (1302, 44), (1303, 4),
  (1304, 44), (1305, Int.negSucc 51), (1306, 6), (1307, 14), (1308, 4), (1309, 4), (1310, 2), (1311, Int.negSucc 5),
  (1312, 28), (1313, Int.negSucc 7), (1314, Int.negSucc 9), (1315, 4), (1318, 10), (1319, Int.negSucc 3), (1320, Int.negSucc 9), (1321, 14),
  (1322, Int.negSucc 1), (1323, 4), (1325, 16), (1327, 6), (1328, Int.negSucc 9), (1329, Int.negSucc 5), (1330, 12), (1331, Int.negSucc 3),
  (1332, Int.negSucc 15), (1334, 18), (1335, Int.negSucc 9), (1336, Int.negSucc 5), (1338, 58), (1339, Int.negSucc 7), (1340, 6), (1342, Int.negSucc 49),
  (1344, Int.negSucc 19), (1345, Int.negSucc 3), (1346, Int.negSucc 45), (1347, Int.negSucc 5), (1348, 8), (1349, 16), (1350, 58), (1351, 18),
  (1352, Int.negSucc 35), (1353, 60), (1354, 102), (1355, 62), (1356, Int.negSucc 35), (1357, 60), (1358, 102), (1359, 62),
  (1360, Int.negSucc 0), (1362, Int.negSucc 4), (1363, 5), (1364, 1), (1365, Int.negSucc 17), (1366, 5), (1367, Int.negSucc 4), (1369, Int.negSucc 9),
  (1373, Int.negSucc 17), (1377, Int.negSucc 21), (1378, 34), (1379, 8), (1380, 12), (1381, 10), (1382, Int.negSucc 33), (1383, 4),
  (1384, Int.negSucc 33), (1385, 34), (1387, Int.negSucc 33), (1388, Int.negSucc 13), (1389, 14), (1391, Int.negSucc 13), (1393, 36), (1395, Int.negSucc 3),
  (1397, 36), (1399, Int.negSucc 39), (1401, 36), (1403, 36), (1405, 36), (1407, 4), (1409, Int.negSucc 4), (1410, Int.negSucc 4),
  (1413, Int.negSucc 4), (1414, Int.negSucc 4), (1417, 18), (1418, 20), (1419, Int.negSucc 1), (1421, 2), (1423, 2), (1424, Int.negSucc 23),
  (1425, 24), (1426, 32), (1427, Int.negSucc 71), (1428, Int.negSucc 23), (1430, 32), (1431, Int.negSucc 47), (1440, 10), (1442, Int.negSucc 3),
  (1443, 6), (1444, Int.negSucc 9), (1445, Int.negSucc 11), (1446, 4), (1447, Int.negSucc 5), (1448, 10), (1450, Int.negSucc 3), (1451, 6),
  (1452, Int.negSucc 9), (1453, 32), (1454, 4), (1455, Int.negSucc 5), (1456, 10), (1458, 2), (1459, Int.negSucc 5), (1460, 8),
  (1462, Int.negSucc 1), (1463, Int.negSucc 11), (1464, 10), (1467, Int.negSucc 9), (1468, 18), (1471, Int.negSucc 17), (1473, 24), (1474, Int.negSucc 39)
]

def block8 : SparseRow.Row := [
  (1475, 64), (1476, Int.negSucc 23), (1477, Int.negSucc 23), (1478, 16), (1479, Int.negSucc 63), (1480, 68), (1482, 68), (1484, 28),
  (1486, 28), (1488, Int.negSucc 27), (1489, 34), (1490, Int.negSucc 3), (1491, Int.negSucc 53), (1492, 4), (1493, Int.negSucc 13), (1494, Int.negSucc 1),
  (1495, 20), (1496, Int.negSucc 7), (1497, Int.negSucc 33), (1498, Int.negSucc 31), (1499, 54), (1500, Int.negSucc 27), (1501, 22), (1502, Int.negSucc 21),
  (1503, Int.negSucc 27), (1504, 12), (1505, Int.negSucc 35), (1506, Int.negSucc 23), (1507, Int.negSucc 29), (1508, 46), (1509, 10), (1510, Int.negSucc 13),
  (1511, Int.negSucc 15), (1512, Int.negSucc 9), (1513, 2), (1514, 6), (1516, Int.negSucc 47), (1517, Int.negSucc 25), (1518, 16), (1522, 24),
  (1523, Int.negSucc 7), (1524, 10), (1526, Int.negSucc 27), (1527, Int.negSucc 9), (1530, Int.negSucc 11), (1531, Int.negSucc 23), (1532, Int.negSucc 9), (1534, 18),
  (1536, Int.negSucc 63), (1537, Int.negSucc 11), (1538, 10), (1539, Int.negSucc 49), (1540, 52), (1542, 2), (1543, 38), (1544, 8),
  (1545, Int.negSucc 43), (1546, 46), (1547, Int.negSucc 5), (1548, 8), (1549, Int.negSucc 43), (1550, 46), (1551, Int.negSucc 5), (1552, 1),
  (1553, 4), (1554, 5), (1555, Int.negSucc 4), (1556, 1), (1558, 5), (1559, Int.negSucc 4), (1561, 10), (1565, Int.negSucc 17),
  (1568, Int.negSucc 1), (1569, 2), (1570, Int.negSucc 1), (1572, Int.negSucc 5), (1573, 6), (1574, Int.negSucc 5), (1577, Int.negSucc 1), (1578, 6),
  (1579, 28), (1580, 36), (1581, Int.negSucc 37), (1582, 42), (1583, 28), (1584, 20), (1585, Int.negSucc 35), (1586, 8),
  (1588, Int.negSucc 19), (1589, 36), (1590, Int.negSucc 15), (1591, Int.negSucc 7), (1592, Int.negSucc 19), (1593, Int.negSucc 35), (1594, 28), (1596, 20),
  (1597, 36), (1598, 32), (1599, Int.negSucc 51), (1600, Int.negSucc 9), (1601, 5), (1603, 15), (1604, Int.negSucc 1), (1605, Int.negSucc 2),
  (1607, Int.negSucc 0), (1609, 5), (1610, 3), (1611, 6), (1612, 14), (1613, 19), (1614, Int.negSucc 1), (1615, 7),
  (1617, 32), (1618, Int.negSucc 11), (1619, Int.negSucc 7), (1621, 56), (1622, Int.negSucc 39), (1623, Int.negSucc 27), (1624, 24), (1625, 20),
  (1626, Int.negSucc 55), (1627, 64), (1628, Int.negSucc 23), (1629, Int.negSucc 3), (1631, Int.negSucc 23), (1633, 36), (1634, Int.negSucc 17), (1635, Int.negSucc 17)
]

def block9 : SparseRow.Row := [
  (1637, 36), (1638, Int.negSucc 37), (1639, 2), (1640, 40), (1641, 32), (1642, 84), (1643, Int.negSucc 71), (1644, Int.negSucc 31),
  (1645, Int.negSucc 23), (1646, Int.negSucc 35), (1647, 24), (1650, 2), (1651, Int.negSucc 11), (1653, Int.negSucc 7), (1654, 2), (1655, Int.negSucc 11),
  (1656, 38), (1657, 14), (1658, 30), (1659, 24), (1660, Int.negSucc 13), (1661, 2), (1662, Int.negSucc 13), (1663, Int.negSucc 7),
  (1665, 6), (1666, Int.negSucc 5), (1668, 6), (1670, Int.negSucc 7), (1671, 14), (1672, Int.negSucc 3), (1676, 4), (1680, 18),
  (1681, Int.negSucc 9), (1682, 56), (1683, 16), (1684, Int.negSucc 17), (1685, 26), (1686, 20), (1687, Int.negSucc 19), (1688, 58),
  (1689, Int.negSucc 49), (1690, 96), (1691, 56), (1692, 26), (1693, Int.negSucc 17), (1694, 64), (1695, 24), (1698, Int.negSucc 1),
  (1699, 2), (1701, Int.negSucc 2), (1702, Int.negSucc 2), (1705, Int.negSucc 29), (1706, Int.negSucc 31), (1707, 2), (1714, 34), (1717, Int.negSucc 9),
  (1719, 4), (1722, 10), (1725, Int.negSucc 9), (1726, Int.negSucc 7), (1727, 4), (1728, 5), (1729, Int.negSucc 43), (1730, Int.negSucc 1),
  (1731, 3), (1732, 5), (1733, Int.negSucc 47), (1734, Int.negSucc 1), (1735, 3), (1736, 5), (1738, Int.negSucc 1), (1739, 3),
  (1740, Int.negSucc 4), (1741, 22), (1742, 2), (1743, Int.negSucc 2), (1748, Int.negSucc 5), (1749, 49), (1750, 39), (1751, 45),
  (1756, Int.negSucc 5), (1757, 46), (1758, 36), (1759, 42), (1765, Int.negSucc 47), (1766, 80), (1767, Int.negSucc 127), (1768, 176),
  (1770, 176), (1773, 48), (1774, Int.negSucc 79), (1775, 128), (1777, Int.negSucc 43), (1778, Int.negSucc 6), (1779, Int.negSucc 36), (1781, Int.negSucc 83),
  (1782, 3), (1783, 37), (1786, Int.negSucc 6), (1787, Int.negSucc 60), (1789, 58), (1790, Int.negSucc 2), (1791, Int.negSucc 54), (1793, 5),
  (1794, 5), (1795, 5), (1796, 1), (1797, 20), (1798, 2), (1799, Int.negSucc 1), (1801, 5), (1802, 5),
  (1803, 5), (1804, 12), (1805, 22), (1806, Int.negSucc 5), (1808, 244), (1809, Int.negSucc 267), (1810, 252), (1811, 252),
  (1812, Int.negSucc 235), (1813, Int.negSucc 219), (1814, Int.negSucc 315), (1815, 340), (1816, 84), (1817, Int.negSucc 283), (1818, 92), (1819, 268)
]

def block10 : SparseRow.Row := [
  (1820, 196), (1821, 260), (1822, 308), (1823, Int.negSucc 411), (1824, 5), (1825, Int.negSucc 0), (1826, Int.negSucc 1), (1827, 3),
  (1828, 5), (1829, 15), (1830, Int.negSucc 1), (1831, 3), (1832, Int.negSucc 4), (1833, Int.negSucc 6), (1834, 2), (1835, Int.negSucc 2),
  (1836, 5), (1837, Int.negSucc 6), (1838, Int.negSucc 1), (1839, 3), (1840, 10), (1845, Int.negSucc 5), (1852, 9), (1853, 6),
  (1857, 48), (1858, Int.negSucc 79), (1859, 128), (1860, Int.negSucc 175), (1862, Int.negSucc 175), (1864, Int.negSucc 79), (1865, Int.negSucc 47), (1867, Int.negSucc 127),
  (1868, 96), (1870, 96), (1872, 48), (1873, Int.negSucc 7), (1874, 24), (1875, 4), (1876, Int.negSucc 55), (1878, Int.negSucc 23),
  (1879, Int.negSucc 3), (1880, Int.negSucc 31), (1881, 12), (1882, Int.negSucc 15), (1883, Int.negSucc 15), (1884, 92), (1885, Int.negSucc 63), (1886, 16),
  (1887, 16), (1888, 5), (1890, Int.negSucc 2), (1891, Int.negSucc 5), (1892, 19), (1894, Int.negSucc 1), (1895, Int.negSucc 16), (1896, 10),
  (1899, Int.negSucc 9), (1901, Int.negSucc 17), (1903, Int.negSucc 17), (1904, Int.negSucc 3), (1905, 4), (1906, Int.negSucc 35), (1907, 48), (1908, 20),
  (1909, Int.negSucc 3), (1911, 4), (1912, 88), (1913, Int.negSucc 19), (1914, 84), (1915, Int.negSucc 3), (1916, 8), (1917, 20),
  (1918, Int.negSucc 43), (1919, 60), (1921, 24), (1922, 66), (1923, 26), (1924, 36), (1925, Int.negSucc 11), (1926, 30),
  (1927, Int.negSucc 9), (1928, Int.negSucc 39), (1929, 64), (1930, 106), (1931, 66), (1932, Int.negSucc 7), (1933, 32), (1934, 74),
  (1935, 34), (1937, Int.negSucc 1), (1938, Int.negSucc 3), (1939, 2), (1941, Int.negSucc 6), (1942, Int.negSucc 6), (1945, 14), (1946, 16),
  (1947, Int.negSucc 1), (1953, Int.negSucc 21), (1954, 34), (1955, 8), (1956, Int.negSucc 9), (1957, 10), (1959, Int.negSucc 9), (1960, Int.negSucc 35),
  (1961, 14), (1962, 34), (1963, Int.negSucc 27), (1964, Int.negSucc 9), (1965, 10), (1967, Int.negSucc 9), (1969, 36), (1971, Int.negSucc 19),
  (1973, Int.negSucc 35), (1975, 8), (1977, 36), (1979, Int.negSucc 19), (1981, Int.negSucc 35), (1983, 52), (1984, 15), (1987, Int.negSucc 14),
  (1988, Int.negSucc 0), (1991, 1), (1992, 4), (1994, 2), (1996, 10), (1998, 2), (1999, Int.negSucc 5), (2001, Int.negSucc 31)
]

def block11 : SparseRow.Row := [
  (2003, 32), (2005, Int.negSucc 55), (2007, 56), (2008, Int.negSucc 23), (2009, 24), (2010, 32), (2011, Int.negSucc 71), (2012, 24),
  (2014, Int.negSucc 31), (2015, 48), (2016, Int.negSucc 28), (2017, 5), (2018, Int.negSucc 9), (2019, Int.negSucc 4), (2020, Int.negSucc 12), (2021, 5),
  (2022, Int.negSucc 9), (2023, Int.negSucc 4), (2024, 21), (2025, Int.negSucc 4), (2026, 10), (2027, 5), (2028, Int.negSucc 34), (2029, 5),
  (2030, Int.negSucc 9), (2031, Int.negSucc 4), (2032, 30), (2033, 6), (2036, Int.negSucc 2), (2041, 6), (2048, 136), (2051, 136),
  (2053, 32), (2054, Int.negSucc 47), (2055, 32), (2056, 40), (2059, 40), (2060, Int.negSucc 31), (2061, 32), (2062, Int.negSucc 47),
  (2064, Int.negSucc 13), (2066, 32), (2067, Int.negSucc 9), (2068, 2), (2070, Int.negSucc 57), (2072, 30), (2074, 8), (2075, Int.negSucc 9),
  (2076, Int.negSucc 27), (2078, 40), (2080, 4), (2081, Int.negSucc 12), (2083, 4), (2085, 2), (2086, 2), (2087, 2),
  (2088, 4), (2089, 3), (2090, Int.negSucc 16), (2091, Int.negSucc 10), (2093, 5), (2094, 5), (2095, 5), (2096, Int.negSucc 87),
  (2097, 16), (2098, Int.negSucc 15), (2099, Int.negSucc 95), (2101, Int.negSucc 15), (2102, 40), (2104, Int.negSucc 247), (2105, 32), (2106, Int.negSucc 63),
  (2107, Int.negSucc 223), (2108, Int.negSucc 39), (2109, Int.negSucc 23), (2111, Int.negSucc 39), (2112, Int.negSucc 35), (2113, 16), (2114, Int.negSucc 17), (2115, Int.negSucc 21),
  (2116, Int.negSucc 3), (2117, 48), (2118, Int.negSucc 49), (2119, 10), (2120, 20), (2121, Int.negSucc 31), (2122, 34), (2123, 6),
  (2124, Int.negSucc 47), (2125, 4), (2126, Int.negSucc 5), (2127, Int.negSucc 33), (2128, Int.negSucc 4), (2132, Int.negSucc 4), (2137, Int.negSucc 5), (2140, 20),
  (2141, 6), (2144, Int.negSucc 5), (2145, 4), (2147, 28), (2148, Int.negSucc 17), (2149, 16), (2150, Int.negSucc 11), (2151, 28),
  (2160, 6), (2161, 26), (2162, 16), (2163, Int.negSucc 31), (2164, Int.negSucc 1), (2165, 18), (2166, 8), (2167, Int.negSucc 23),
  (2168, 94), (2169, 114), (2170, 104), (2171, Int.negSucc 119), (2172, Int.negSucc 49), (2173, Int.negSucc 69), (2174, Int.negSucc 59), (2175, 76),
  (2177, 5), (2178, 5), (2179, 5), (2181, 5), (2182, 5), (2183, 5), (2184, Int.negSucc 5), (2185, Int.negSucc 15)
]

def block12 : SparseRow.Row := [
  (2186, Int.negSucc 25), (2187, Int.negSucc 19), (2188, 6), (2189, Int.negSucc 3), (2190, 6), (2193, 10), (2194, Int.negSucc 13), (2197, 10),
  (2198, Int.negSucc 13), (2199, Int.negSucc 11), (2208, 102), (2209, Int.negSucc 9), (2210, 20), (2211, 10), (2212, 42), (2213, Int.negSucc 9),
  (2214, 20), (2215, 10), (2216, Int.negSucc 65), (2217, 10), (2218, Int.negSucc 19), (2219, Int.negSucc 9), (2220, Int.negSucc 9), (2221, 10),
  (2222, Int.negSucc 19), (2223, Int.negSucc 9), (2224, 4), (2225, 7), (2226, 6), (2227, Int.negSucc 6), (2229, 7), (2230, 10),
  (2231, Int.negSucc 6), (2232, 10), (2234, Int.negSucc 9), (2236, Int.negSucc 17), (2238, 18), (2240, Int.negSucc 3), (2243, Int.negSucc 3), (2244, Int.negSucc 11),
  (2247, Int.negSucc 11), (2249, 16), (2250, Int.negSucc 23), (2251, 16), (2252, 72), (2253, 16), (2254, Int.negSucc 23), (2255, 88),
  (2257, Int.negSucc 19), (2258, 7), (2259, Int.negSucc 10), (2262, Int.negSucc 2), (2263, 11), (2265, 28), (2266, Int.negSucc 6), (2267, 39),
  (2269, 22), (2270, Int.negSucc 2), (2271, 33), (2272, 5), (2276, Int.negSucc 1), (2278, 5), (2279, Int.negSucc 4), (2280, 5),
  (2284, 5), (2285, Int.negSucc 11), (2288, 160), (2290, 80), (2291, 120), (2292, Int.negSucc 151), (2293, Int.negSucc 47), (2294, Int.negSucc 143),
  (2295, 32), (2296, Int.negSucc 111), (2297, Int.negSucc 127), (2299, Int.negSucc 23), (2300, Int.negSucc 31), (2301, 104), (2302, Int.negSucc 23), (2303, Int.negSucc 119)
]

end Binding6

end Brent.Paper2.ActualJacobianKernel
