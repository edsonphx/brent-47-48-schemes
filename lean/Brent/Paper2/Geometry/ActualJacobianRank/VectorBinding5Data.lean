import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding5

def block0 : SparseRow.Row := [
  (0, 24), (1, Int.negSucc 87), (2, 92), (4, Int.negSucc 127), (5, 64), (6, 244), (7, 152), (8, Int.negSucc 19),
  (9, 84), (10, Int.negSucc 95), (11, Int.negSucc 3), (13, Int.negSucc 63), (14, 116), (15, 24), (16, Int.negSucc 6), (20, 45),
  (24, Int.negSucc 57), (25, Int.negSucc 5), (29, Int.negSucc 5), (32, Int.negSucc 51), (33, 52), (35, Int.negSucc 51), (36, Int.negSucc 23), (37, 24),
  (39, Int.negSucc 23), (40, Int.negSucc 9), (41, 76), (42, 62), (43, Int.negSucc 37), (44, Int.negSucc 65), (46, Int.negSucc 61), (47, Int.negSucc 37),
  (48, Int.negSucc 85), (49, Int.negSucc 37), (50, Int.negSucc 51), (51, 38), (52, 162), (53, 38), (54, 52), (55, Int.negSucc 37),
  (56, 166), (57, 38), (58, 52), (59, Int.negSucc 37), (60, Int.negSucc 109), (61, Int.negSucc 37), (62, Int.negSucc 51), (63, 38),
  (64, Int.negSucc 58), (65, Int.negSucc 139), (66, 19), (67, Int.negSucc 61), (68, 59), (69, 78), (70, Int.negSucc 18), (73, Int.negSucc 11),
  (75, Int.negSucc 11), (77, Int.negSucc 43), (79, Int.negSucc 43), (81, Int.negSucc 255), (82, Int.negSucc 47), (83, Int.negSucc 55), (84, Int.negSucc 151), (85, 256),
  (86, 48), (87, Int.negSucc 95), (88, 28), (91, 28), (92, Int.negSucc 123), (95, Int.negSucc 123), (96, Int.negSucc 11), (98, 11),
  (99, 25), (100, 12), (102, 27), (103, Int.negSucc 24), (104, 12), (106, 67), (107, Int.negSucc 24), (108, 12),
  (110, 91), (111, Int.negSucc 24), (112, Int.negSucc 44), (114, 19), (115, Int.negSucc 18), (117, Int.negSucc 18), (120, Int.negSucc 44), (121, Int.negSucc 38),
  (122, 19), (123, Int.negSucc 18), (129, 56), (130, Int.negSucc 55), (132, 48), (135, 48), (137, Int.negSucc 151), (138, 152),
  (140, 48), (143, 48), (144, Int.negSucc 23), (145, 88), (147, 140), (148, Int.negSucc 23), (149, 88), (150, 48),
  (151, 92), (152, 24), (153, 88), (154, 80), (155, Int.negSucc 59), (156, 24), (157, 88), (158, 4),
  (159, Int.negSucc 135), (160, 19), (161, Int.negSucc 25), (162, Int.negSucc 44), (164, 45), (166, Int.negSucc 44), (168, 44), (169, Int.negSucc 1),
  (170, Int.negSucc 26), (171, Int.negSucc 56), (172, 50), (173, 36), (175, 76), (176, Int.negSucc 23), (177, 36), (178, 40)
]

def block1 : SparseRow.Row := [
  (179, Int.negSucc 175), (180, Int.negSucc 23), (181, 36), (182, 12), (183, Int.negSucc 147), (186, Int.negSucc 227), (187, 304), (190, Int.negSucc 123),
  (191, 200), (192, Int.negSucc 51), (193, Int.negSucc 111), (194, 16), (195, 24), (196, Int.negSucc 23), (197, 36), (198, Int.negSucc 91),
  (199, 52), (200, Int.negSucc 55), (201, Int.negSucc 115), (202, 12), (203, 28), (204, 48), (205, Int.negSucc 11), (206, 116),
  (207, Int.negSucc 75), (209, Int.negSucc 42), (210, Int.negSucc 25), (211, Int.negSucc 25), (213, Int.negSucc 42), (214, Int.negSucc 25), (215, Int.negSucc 25), (216, 12),
  (218, Int.negSucc 11), (219, Int.negSucc 11), (220, Int.negSucc 43), (222, 44), (223, 44), (227, Int.negSucc 9), (231, Int.negSucc 37), (233, 38),
  (234, 114), (237, 38), (238, 114), (239, 28), (240, 114), (241, Int.negSucc 73), (242, Int.negSucc 153), (243, Int.negSucc 37),
  (244, Int.negSucc 189), (245, Int.negSucc 1), (246, 230), (247, Int.negSucc 37), (248, Int.negSucc 193), (249, Int.negSucc 5), (250, 234), (251, Int.negSucc 41),
  (252, 138), (253, Int.negSucc 49), (254, Int.negSucc 177), (255, Int.negSucc 13), (260, Int.negSucc 58), (261, Int.negSucc 58), (262, 19), (263, 19),
  (265, 25), (267, 25), (268, Int.negSucc 58), (269, Int.negSucc 77), (270, 19), (276, 10), (279, Int.negSucc 23), (280, 128),
  (281, Int.negSucc 127), (282, 128), (284, Int.negSucc 9), (287, 24), (289, 44), (291, 58), (293, Int.negSucc 43), (295, Int.negSucc 19),
  (297, Int.negSucc 43), (299, 20), (301, Int.negSucc 43), (303, 44), (305, Int.negSucc 37), (308, Int.negSucc 44), (310, 19), (311, Int.negSucc 18),
  (313, Int.negSucc 24), (316, 45), (317, 31), (318, Int.negSucc 18), (319, 19), (320, 48), (321, 96), (322, Int.negSucc 271),
  (323, 528), (325, 208), (327, Int.negSucc 207), (328, Int.negSucc 47), (330, 272), (331, Int.negSucc 623), (333, 96), (335, Int.negSucc 95),
  (336, Int.negSucc 49), (337, Int.negSucc 109), (338, 18), (339, 22), (340, Int.negSucc 25), (341, 34), (342, Int.negSucc 93), (343, 54),
  (344, Int.negSucc 101), (345, Int.negSucc 161), (346, Int.negSucc 33), (347, 74), (348, 102), (349, 162), (350, 34), (351, Int.negSucc 73),
  (352, 39), (355, Int.negSucc 24), (356, Int.negSucc 18), (359, 19), (363, 14), (371, 14), (373, 38), (374, 114)
]

def block2 : SparseRow.Row := [
  (379, Int.negSucc 37), (381, 38), (382, 114), (385, 64), (386, Int.negSucc 53), (387, 38), (389, Int.negSucc 63), (390, 54),
  (391, Int.negSucc 37), (394, 66), (395, 66), (398, 38), (399, 38), (400, Int.negSucc 99), (401, Int.negSucc 13), (402, 100),
  (403, 62), (405, Int.negSucc 9), (407, 38), (409, Int.negSucc 113), (410, Int.negSucc 89), (411, Int.negSucc 51), (412, Int.negSucc 89), (413, Int.negSucc 87),
  (415, 38), (417, Int.negSucc 13), (418, Int.negSucc 85), (419, 14), (420, Int.negSucc 23), (421, 38), (422, 62), (423, Int.negSucc 37),
  (424, Int.negSucc 103), (425, 52), (427, Int.negSucc 89), (428, Int.negSucc 13), (429, Int.negSucc 37), (430, 14), (433, 19), (434, 26),
  (435, Int.negSucc 18), (437, 19), (438, 26), (439, Int.negSucc 18), (440, 26), (441, 19), (442, 26), (443, Int.negSucc 18),
  (444, 12), (445, Int.negSucc 18), (446, Int.negSucc 25), (447, 19), (448, 6), (449, Int.negSucc 106), (450, Int.negSucc 100), (451, Int.negSucc 62),
  (453, Int.negSucc 18), (454, Int.negSucc 18), (455, Int.negSucc 18), (456, Int.negSucc 5), (457, 160), (458, 154), (459, 116), (465, 512),
  (466, 96), (467, 112), (468, Int.negSucc 151), (471, Int.negSucc 151), (472, Int.negSucc 319), (473, 512), (474, 96), (475, Int.negSucc 207),
  (476, Int.negSucc 151), (479, Int.negSucc 151), (480, Int.negSucc 57), (481, 2), (482, Int.negSucc 125), (483, 86), (484, 134), (485, 74),
  (486, 202), (487, Int.negSucc 161), (488, 138), (489, 78), (490, 206), (491, Int.negSucc 165), (492, Int.negSucc 81), (493, Int.negSucc 21),
  (494, Int.negSucc 149), (495, 110), (497, Int.negSucc 37), (499, Int.negSucc 37), (500, Int.negSucc 58), (501, Int.negSucc 77), (502, 19), (505, Int.negSucc 24),
  (507, Int.negSucc 24), (508, 59), (509, 109), (510, Int.negSucc 18), (511, 31), (513, Int.negSucc 37), (514, Int.negSucc 113), (519, Int.negSucc 51),
  (521, 38), (522, 114), (523, Int.negSucc 23), (527, Int.negSucc 23), (529, Int.negSucc 225), (530, Int.negSucc 37), (531, Int.negSucc 163), (533, 86),
  (534, 78), (535, 36), (536, Int.negSucc 75), (537, Int.negSucc 201), (538, 38), (539, Int.negSucc 139), (541, 214), (542, 78),
  (543, 164), (544, 10), (547, 52), (548, 90), (553, Int.negSucc 115), (554, Int.negSucc 115), (555, Int.negSucc 61), (556, 90)
]

def block3 : SparseRow.Row := [
  (557, 38), (558, 38), (561, Int.negSucc 27), (562, Int.negSucc 47), (563, 14), (564, Int.negSucc 37), (568, Int.negSucc 79), (569, 52),
  (570, Int.negSucc 113), (572, Int.negSucc 37), (576, 12), (579, Int.negSucc 24), (580, Int.negSucc 11), (582, Int.negSucc 37), (583, 25), (584, 12),
  (586, Int.negSucc 1), (587, Int.negSucc 24), (588, 12), (590, 50), (591, Int.negSucc 24), (592, 69), (593, 43), (594, Int.negSucc 42),
  (595, Int.negSucc 42), (596, Int.negSucc 18), (598, 19), (599, 19), (600, Int.negSucc 15), (601, Int.negSucc 42), (602, Int.negSucc 9), (603, Int.negSucc 9),
  (608, Int.negSucc 47), (611, Int.negSucc 47), (613, 152), (614, Int.negSucc 151), (616, Int.negSucc 47), (617, 320), (618, Int.negSucc 319), (619, Int.negSucc 47),
  (621, 152), (622, Int.negSucc 151), (624, 24), (626, 44), (627, Int.negSucc 49), (628, 24), (630, 72), (631, Int.negSucc 49),
  (632, Int.negSucc 23), (634, Int.negSucc 123), (635, 50), (636, Int.negSucc 23), (638, Int.negSucc 123), (639, 50), (640, Int.negSucc 44), (642, 45),
  (644, Int.negSucc 44), (646, 45), (648, Int.negSucc 45), (649, 17), (650, 58), (651, 57), (653, Int.negSucc 16), (654, Int.negSucc 11),
  (655, Int.negSucc 56), (656, 24), (659, 24), (660, 24), (661, Int.negSucc 151), (662, 152), (663, 24), (672, Int.negSucc 66),
  (675, Int.negSucc 62), (676, Int.negSucc 14), (678, 14), (679, 25), (680, 65), (682, Int.negSucc 77), (683, 63), (684, Int.negSucc 78),
  (686, Int.negSucc 49), (687, 25), (688, Int.negSucc 18), (690, 19), (691, Int.negSucc 18), (697, Int.negSucc 5), (700, Int.negSucc 18), (704, 4),
  (705, 108), (706, Int.negSucc 259), (707, 100), (708, Int.negSucc 203), (709, 524), (710, Int.negSucc 219), (711, Int.negSucc 147), (712, Int.negSucc 99),
  (713, Int.negSucc 107), (714, 260), (715, Int.negSucc 195), (716, Int.negSucc 147), (717, 468), (718, Int.negSucc 163), (719, Int.negSucc 91), (720, 56),
  (721, Int.negSucc 131), (722, Int.negSucc 95), (723, Int.negSucc 95), (724, Int.negSucc 131), (725, 56), (726, 172), (727, 20), (728, 4),
  (729, Int.negSucc 183), (730, Int.negSucc 43), (731, Int.negSucc 147), (732, Int.negSucc 3), (733, 184), (734, 44), (735, 148), (739, 14),
  (740, Int.negSucc 18), (743, 19), (744, 53), (747, Int.negSucc 66), (753, 10), (754, Int.negSucc 9), (755, Int.negSucc 23), (756, Int.negSucc 37)
]

def block4 : SparseRow.Row := [
  (757, 38), (758, Int.negSucc 37), (760, Int.negSucc 79), (761, 90), (762, Int.negSucc 89), (763, Int.negSucc 23), (764, Int.negSucc 37), (765, 38),
  (766, Int.negSucc 37), (768, Int.negSucc 83), (769, Int.negSucc 131), (770, 52), (771, Int.negSucc 127), (772, Int.negSucc 131), (773, Int.negSucc 83), (774, 52),
  (775, Int.negSucc 127), (776, 80), (777, Int.negSucc 107), (778, Int.negSucc 51), (779, Int.negSucc 51), (780, 156), (781, Int.negSucc 31), (782, Int.negSucc 51),
  (783, Int.negSucc 51), (785, 31), (786, 12), (787, 57), (789, 17), (790, 31), (791, 76), (793, 12),
  (794, 12), (796, 44), (798, Int.negSucc 43), (800, Int.negSucc 95), (801, 76), (802, Int.negSucc 103), (803, 8), (804, Int.negSucc 151),
  (805, 76), (806, Int.negSucc 131), (807, Int.negSucc 19), (808, Int.negSucc 171), (809, 180), (811, Int.negSucc 67), (812, 36), (813, 180),
  (814, 104), (815, 36), (816, 76), (817, Int.negSucc 139), (818, 40), (819, Int.negSucc 51), (820, 48), (821, Int.negSucc 111),
  (822, 68), (823, Int.negSucc 23), (824, 4), (825, 60), (826, Int.negSucc 119), (827, Int.negSucc 27), (828, 4), (829, 60),
  (830, Int.negSucc 119), (831, Int.negSucc 27), (836, 12), (837, 17), (839, 57), (840, 25), (842, Int.negSucc 24), (844, Int.negSucc 6),
  (845, 17), (846, 19), (847, 57), (852, Int.negSucc 65), (854, Int.negSucc 61), (855, Int.negSucc 37), (856, 128), (857, Int.negSucc 127),
  (859, 128), (860, 66), (862, 62), (863, 38), (866, Int.negSucc 37), (867, 62), (868, Int.negSucc 177), (869, 38),
  (870, 256), (871, Int.negSucc 11), (873, Int.negSucc 79), (874, 38), (875, Int.negSucc 141), (876, 178), (877, Int.negSucc 89), (878, Int.negSucc 255),
  (879, Int.negSucc 39), (880, Int.negSucc 84), (881, 213), (882, 137), (883, 175), (884, Int.negSucc 202), (885, Int.negSucc 78), (886, 175),
  (887, 39), (888, 201), (889, Int.negSucc 202), (890, Int.negSucc 252), (891, Int.negSucc 164), (892, Int.negSucc 240), (893, Int.negSucc 78), (894, 213),
  (895, 39), (897, 38), (898, Int.negSucc 47), (899, 10), (900, Int.negSucc 57), (901, 86), (903, Int.negSucc 23), (904, Int.negSucc 127),
  (905, 90), (906, Int.negSucc 27), (907, Int.negSucc 61), (908, 58), (909, Int.negSucc 85), (910, Int.negSucc 37), (911, 62), (912, 194)
]

def block5 : SparseRow.Row := [
  (913, Int.negSucc 129), (914, 50), (915, 142), (916, 166), (917, Int.negSucc 101), (918, 22), (919, 114), (920, Int.negSucc 113),
  (921, 50), (922, 30), (923, Int.negSucc 61), (924, Int.negSucc 113), (925, 50), (926, 30), (927, Int.negSucc 61), (928, 38),
  (930, Int.negSucc 37), (932, Int.negSucc 30), (933, Int.negSucc 16), (934, 19), (935, Int.negSucc 56), (936, 25), (938, Int.negSucc 24), (941, 17),
  (942, 12), (943, 57), (945, Int.negSucc 37), (946, 24), (950, 52), (953, 38), (958, 24), (960, 24),
  (962, 348), (963, Int.negSucc 49), (964, Int.negSucc 23), (966, Int.negSucc 423), (967, 50), (968, Int.negSucc 23), (970, Int.negSucc 427), (971, 50),
  (972, 24), (974, 372), (975, Int.negSucc 49), (977, Int.negSucc 6), (979, Int.negSucc 6), (981, 45), (983, 45), (984, Int.negSucc 58),
  (985, Int.negSucc 135), (986, 19), (987, Int.negSucc 57), (988, Int.negSucc 58), (989, Int.negSucc 77), (990, 19), (993, Int.negSucc 103), (994, 104),
  (997, Int.negSucc 47), (998, 48), (1000, Int.negSucc 23), (1003, Int.negSucc 23), (1004, 24), (1005, Int.negSucc 151), (1006, 152), (1007, 24),
  (1009, 14), (1010, 106), (1011, Int.negSucc 139), (1012, Int.negSucc 51), (1013, Int.negSucc 101), (1014, Int.negSucc 89), (1015, 140), (1016, 24),
  (1017, Int.negSucc 61), (1018, 130), (1019, Int.negSucc 63), (1020, 76), (1021, Int.negSucc 101), (1022, 38), (1023, 140), (1024, 78),
  (1025, 12), (1026, 12), (1027, Int.negSucc 139), (1028, Int.negSucc 101), (1029, 12), (1030, 12), (1031, 12), (1032, 64),
  (1033, Int.negSucc 51), (1034, Int.negSucc 51), (1035, Int.negSucc 125), (1036, 90), (1037, 38), (1038, 38), (1040, 38), (1042, Int.negSucc 75),
  (1043, 100), (1047, 114), (1048, 38), (1050, Int.negSucc 89), (1051, 166), (1055, 114), (1057, Int.negSucc 43), (1059, Int.negSucc 49),
  (1061, 44), (1063, 12), (1065, Int.negSucc 43), (1067, Int.negSucc 51), (1069, Int.negSucc 43), (1076, Int.negSucc 121), (1077, Int.negSucc 42), (1078, 96),
  (1079, 96), (1080, Int.negSucc 24), (1082, 25), (1083, 25), (1084, Int.negSucc 102), (1085, Int.negSucc 42), (1086, 77), (1087, 77),
  (1092, 48), (1094, Int.negSucc 271), (1095, 624), (1097, 512), (1099, Int.negSucc 511), (1100, Int.negSucc 47), (1102, 272), (1103, Int.negSucc 623)
]

def block6 : SparseRow.Row := [
  (1104, Int.negSucc 137), (1105, 74), (1106, 6), (1107, Int.negSucc 85), (1108, 62), (1109, 2), (1110, Int.negSucc 81), (1111, 10),
  (1112, Int.negSucc 141), (1113, 78), (1114, 2), (1115, Int.negSucc 89), (1116, Int.negSucc 37), (1117, Int.negSucc 25), (1118, 106), (1119, 14),
  (1120, 26), (1121, 43), (1124, Int.negSucc 87), (1125, Int.negSucc 42), (1126, 62), (1127, 62), (1128, Int.negSucc 11), (1130, 12),
  (1131, 12), (1132, Int.negSucc 43), (1134, 44), (1135, 44), (1137, 38), (1138, Int.negSucc 75), (1141, Int.negSucc 37), (1146, 14),
  (1150, Int.negSucc 61), (1153, Int.negSucc 123), (1154, 90), (1155, Int.negSucc 165), (1157, 124), (1158, Int.negSucc 89), (1159, 166), (1160, Int.negSucc 3),
  (1161, 60), (1162, 130), (1163, Int.negSucc 13), (1164, 24), (1165, 88), (1166, 130), (1167, Int.negSucc 13), (1169, 10),
  (1171, Int.negSucc 37), (1173, 10), (1175, Int.negSucc 37), (1176, 26), (1177, Int.negSucc 139), (1178, Int.negSucc 115), (1179, Int.negSucc 77), (1180, 52),
  (1181, 126), (1182, 38), (1185, Int.negSucc 23), (1186, Int.negSucc 51), (1187, 14), (1188, 24), (1190, 76), (1191, Int.negSucc 37),
  (1192, 104), (1193, Int.negSucc 89), (1194, 166), (1195, Int.negSucc 13), (1196, 14), (1198, 76), (1200, 36), (1201, Int.negSucc 99),
  (1202, 180), (1203, 88), (1204, 36), (1205, Int.negSucc 99), (1206, 180), (1207, 88), (1208, 88), (1209, Int.negSucc 151),
  (1210, 232), (1211, 140), (1212, Int.negSucc 11), (1213, 76), (1214, Int.negSucc 155), (1215, Int.negSucc 63), (1217, Int.negSucc 6), (1218, Int.negSucc 6),
  (1219, Int.negSucc 6), (1221, 45), (1222, 45), (1223, 45), (1224, 6), (1225, Int.negSucc 101), (1226, Int.negSucc 95), (1227, Int.negSucc 57),
  (1228, 6), (1229, Int.negSucc 43), (1230, Int.negSucc 37), (1234, 52), (1238, 24), (1241, Int.negSucc 37), (1242, 76), (1245, 38),
  (1248, 38), (1249, Int.negSucc 279), (1251, Int.negSucc 89), (1252, 38), (1253, Int.negSucc 155), (1255, Int.negSucc 89), (1256, 38), (1257, Int.negSucc 179),
  (1259, Int.negSucc 89), (1260, 38), (1261, Int.negSucc 27), (1263, Int.negSucc 89), (1267, Int.negSucc 75), (1271, Int.negSucc 75), (1273, Int.negSucc 11), (1274, Int.negSucc 11),
  (1277, 44), (1278, 44), (1280, Int.negSucc 19), (1282, Int.negSucc 19), (1284, Int.negSucc 75), (1286, Int.negSucc 75), (1289, 104), (1290, 48)
]

def block7 : SparseRow.Row := [
  (1291, 56), (1292, 56), (1293, 104), (1294, 104), (1295, 56), (1297, Int.negSucc 63), (1298, 130), (1299, 38),
  (1300, Int.negSucc 75), (1301, 12), (1302, 130), (1303, 38), (1304, 28), (1305, Int.negSucc 27), (1306, 38), (1307, 38),
  (1308, 76), (1309, Int.negSucc 75), (1310, 10), (1311, 10), (1312, Int.negSucc 23), (1313, 100), (1314, 62), (1315, 100),
  (1318, 38), (1320, Int.negSucc 25), (1321, Int.negSucc 101), (1322, Int.negSucc 89), (1323, Int.negSucc 51), (1325, Int.negSucc 11), (1327, 38), (1328, Int.negSucc 37),
  (1329, Int.negSucc 13), (1331, Int.negSucc 23), (1332, Int.negSucc 51), (1334, 14), (1335, Int.negSucc 37), (1336, Int.negSucc 13), (1338, Int.negSucc 61), (1340, 14),
  (1342, 62), (1344, Int.negSucc 255), (1345, 320), (1346, 140), (1347, 232), (1348, 180), (1349, Int.negSucc 243), (1350, Int.negSucc 63),
  (1351, Int.negSucc 155), (1352, 100), (1353, Int.negSucc 163), (1354, 16), (1355, Int.negSucc 75), (1356, 52), (1357, Int.negSucc 115), (1358, 64),
  (1359, Int.negSucc 27), (1360, 45), (1362, Int.negSucc 18), (1363, 19), (1364, Int.negSucc 44), (1365, 62), (1366, 19), (1367, Int.negSucc 18),
  (1369, 12), (1373, 44), (1377, Int.negSucc 65), (1378, Int.negSucc 61), (1379, 28), (1380, 76), (1381, Int.negSucc 9), (1382, 62),
  (1383, 48), (1384, Int.negSucc 13), (1385, 14), (1387, Int.negSucc 13), (1388, 62), (1389, Int.negSucc 61), (1391, 62), (1393, Int.negSucc 87),
  (1395, Int.negSucc 183), (1397, Int.negSucc 87), (1399, Int.negSucc 59), (1401, Int.negSucc 87), (1403, Int.negSucc 83), (1405, Int.negSucc 87), (1407, 68), (1409, 45),
  (1410, 45), (1413, 45), (1414, 45), (1417, 46), (1418, 46), (1419, 76), (1423, Int.negSucc 75), (1424, 24),
  (1425, 152), (1426, Int.negSucc 135), (1427, 160), (1428, 24), (1430, Int.negSucc 135), (1431, 312), (1440, 38), (1441, 52),
  (1443, Int.negSucc 89), (1444, Int.negSucc 37), (1445, Int.negSucc 127), (1447, 90), (1448, 38), (1451, Int.negSucc 89), (1452, Int.negSucc 37), (1455, 90),
  (1456, Int.negSucc 35), (1459, 50), (1460, Int.negSucc 25), (1463, 12), (1464, Int.negSucc 11), (1467, 12), (1468, Int.negSucc 43), (1471, 44),
  (1473, Int.negSucc 103), (1474, Int.negSucc 47), (1475, Int.negSucc 55), (1476, Int.negSucc 151), (1477, 104), (1478, Int.negSucc 103), (1479, 56), (1480, 28)
]

def block8 : SparseRow.Row := [
  (1482, 28), (1484, Int.negSucc 123), (1486, Int.negSucc 123), (1488, 124), (1489, 14), (1490, 230), (1491, Int.negSucc 139), (1492, Int.negSucc 99),
  (1493, Int.negSucc 177), (1494, Int.negSucc 137), (1495, 216), (1496, Int.negSucc 203), (1497, Int.negSucc 13), (1498, Int.negSucc 309), (1499, 140), (1500, 48),
  (1501, 178), (1502, 86), (1503, Int.negSucc 215), (1504, Int.negSucc 111), (1505, 164), (1506, 164), (1507, 126), (1508, Int.negSucc 229),
  (1509, Int.negSucc 105), (1510, 202), (1511, 12), (1512, Int.negSucc 175), (1513, 178), (1514, 228), (1515, 140), (1516, 280),
  (1517, 118), (1518, Int.negSucc 251), (1522, Int.negSucc 99), (1523, Int.negSucc 23), (1524, 38), (1526, 24), (1527, Int.negSucc 37), (1530, 152),
  (1531, Int.negSucc 51), (1532, Int.negSucc 37), (1534, Int.negSucc 61), (1536, Int.negSucc 183), (1537, Int.negSucc 371), (1538, 144), (1539, Int.negSucc 335), (1540, 108),
  (1541, 296), (1542, Int.negSucc 67), (1543, 260), (1544, 28), (1545, 216), (1546, 12), (1547, 180), (1548, Int.negSucc 19),
  (1549, 168), (1550, 60), (1551, 132), (1552, Int.negSucc 44), (1554, 19), (1555, Int.negSucc 18), (1556, Int.negSucc 44), (1558, 19),
  (1559, Int.negSucc 18), (1561, Int.negSucc 11), (1565, 44), (1568, Int.negSucc 9), (1569, 10), (1570, Int.negSucc 9), (1572, Int.negSucc 37), (1573, 38),
  (1574, Int.negSucc 37), (1577, 10), (1578, Int.negSucc 9), (1579, Int.negSucc 23), (1580, 28), (1581, Int.negSucc 17), (1582, 18), (1583, Int.negSucc 23),
  (1584, Int.negSucc 23), (1585, 88), (1586, Int.negSucc 139), (1588, 24), (1589, Int.negSucc 87), (1590, 140), (1592, 24), (1593, 88),
  (1594, 220), (1595, Int.negSucc 47), (1596, Int.negSucc 23), (1597, Int.negSucc 87), (1598, Int.negSucc 87), (1599, Int.negSucc 27), (1600, 26), (1601, 19),
  (1603, Int.negSucc 6), (1605, 45), (1607, 45), (1609, 44), (1610, 19), (1611, 49), (1612, Int.negSucc 77), (1613, 10),
  (1615, 88), (1617, Int.negSucc 103), (1618, Int.negSucc 59), (1619, 240), (1621, Int.negSucc 47), (1622, 136), (1623, Int.negSucc 163), (1624, Int.negSucc 23),
  (1625, 12), (1626, 48), (1627, Int.negSucc 159), (1628, 24), (1629, Int.negSucc 11), (1631, 112), (1633, Int.negSucc 123), (1634, 90),
  (1635, Int.negSucc 165), (1637, Int.negSucc 123), (1638, 14), (1639, Int.negSucc 89), (1640, 100), (1641, 164), (1642, 82), (1643, 34)
]

def block9 : SparseRow.Row := [
  (1644, Int.negSucc 51), (1645, Int.negSucc 115), (1646, 22), (1647, Int.negSucc 137), (1650, 38), (1654, 38), (1656, 52), (1657, 128),
  (1658, 116), (1659, 78), (1660, Int.negSucc 37), (1661, Int.negSucc 49), (1662, Int.negSucc 37), (1665, 14), (1666, 62), (1667, 24),
  (1668, 14), (1670, 76), (1671, 38), (1672, Int.negSucc 23), (1674, Int.negSucc 75), (1676, 24), (1678, 76), (1680, Int.negSucc 189),
  (1681, 126), (1682, Int.negSucc 45), (1683, Int.negSucc 137), (1684, Int.negSucc 65), (1685, 2), (1686, 78), (1687, Int.negSucc 13), (1688, Int.negSucc 89),
  (1689, 26), (1690, 54), (1691, Int.negSucc 37), (1692, 62), (1693, Int.negSucc 125), (1694, 206), (1695, 114), (1699, Int.negSucc 75),
  (1701, Int.negSucc 18), (1702, Int.negSucc 18), (1705, Int.negSucc 38), (1706, Int.negSucc 38), (1707, Int.negSucc 75), (1714, 14), (1717, Int.negSucc 37), (1722, Int.negSucc 37),
  (1725, Int.negSucc 37), (1728, 19), (1729, Int.negSucc 25), (1731, Int.negSucc 44), (1732, 19), (1733, Int.negSucc 25), (1735, Int.negSucc 44), (1736, 19),
  (1739, Int.negSucc 44), (1740, Int.negSucc 18), (1741, 38), (1743, 45), (1748, 6), (1749, Int.negSucc 18), (1750, Int.negSucc 12), (1751, 25),
  (1753, 25), (1754, 25), (1755, 25), (1756, 6), (1757, Int.negSucc 37), (1758, Int.negSucc 31), (1759, 6), (1765, 208),
  (1766, 96), (1767, 112), (1768, 512), (1770, 512), (1773, Int.negSucc 207), (1774, Int.negSucc 95), (1775, Int.negSucc 111), (1777, Int.negSucc 25),
  (1778, Int.negSucc 18), (1779, 5), (1781, 62), (1782, 19), (1783, Int.negSucc 132), (1786, Int.negSucc 18), (1787, 3), (1789, Int.negSucc 49),
  (1790, Int.negSucc 18), (1791, 145), (1793, 19), (1794, 19), (1795, 19), (1796, 19), (1797, 2), (1801, 44),
  (1802, 44), (1803, 44), (1804, Int.negSucc 37), (1805, Int.negSucc 87), (1806, Int.negSucc 37), (1808, Int.negSucc 347), (1809, 292), (1810, 12),
  (1811, Int.negSucc 291), (1812, 52), (1813, Int.negSucc 11), (1814, 164), (1815, Int.negSucc 459), (1816, Int.negSucc 763), (1817, 196), (1818, Int.negSucc 403),
  (1819, Int.negSucc 195), (1820, Int.negSucc 203), (1821, 164), (1822, Int.negSucc 315), (1823, 308), (1824, 19), (1825, Int.negSucc 58), (1827, Int.negSucc 44),
  (1828, 19), (1829, 17), (1831, Int.negSucc 44), (1832, Int.negSucc 18), (1833, 57), (1835, 45), (1836, 19), (1837, Int.negSucc 46)
]

def block10 : SparseRow.Row := [
  (1839, Int.negSucc 44), (1840, 38), (1845, 6), (1848, 25), (1852, Int.negSucc 30), (1853, Int.negSucc 5), (1857, Int.negSucc 207), (1858, Int.negSucc 95),
  (1859, Int.negSucc 111), (1860, Int.negSucc 207), (1862, Int.negSucc 207), (1864, Int.negSucc 95), (1865, 208), (1867, 112), (1868, Int.negSucc 95), (1870, Int.negSucc 95),
  (1872, Int.negSucc 47), (1874, Int.negSucc 51), (1875, 128), (1876, 48), (1878, 52), (1879, Int.negSucc 127), (1880, 52), (1881, 128),
  (1882, 52), (1883, 52), (1884, 80), (1885, Int.negSucc 203), (1886, Int.negSucc 51), (1887, Int.negSucc 51), (1888, 11), (1890, Int.negSucc 18),
  (1891, Int.negSucc 15), (1892, Int.negSucc 58), (1895, 59), (1896, Int.negSucc 11), (1899, 12), (1901, 44), (1903, 44), (1904, 84),
  (1905, Int.negSucc 179), (1906, 8), (1907, Int.negSucc 27), (1908, Int.negSucc 83), (1909, 180), (1910, 68), (1911, Int.negSucc 47), (1912, 104),
  (1913, Int.negSucc 75), (1914, 48), (1915, 56), (1916, Int.negSucc 199), (1917, 76), (1918, Int.negSucc 95), (1919, Int.negSucc 103), (1921, Int.negSucc 63),
  (1922, 116), (1923, 24), (1924, Int.negSucc 123), (1925, 60), (1926, 240), (1927, 148), (1928, Int.negSucc 99), (1929, 36),
  (1930, 216), (1931, 124), (1932, Int.negSucc 251), (1933, 188), (1934, 368), (1935, 276), (1937, Int.negSucc 137), (1938, Int.negSucc 137),
  (1939, Int.negSucc 75), (1941, Int.negSucc 18), (1942, Int.negSucc 18), (1945, 191), (1946, 191), (1947, 76), (1953, Int.negSucc 65), (1954, Int.negSucc 61),
  (1955, 28), (1956, Int.negSucc 37), (1957, 38), (1959, Int.negSucc 37), (1960, Int.negSucc 79), (1961, 14), (1962, Int.negSucc 61), (1963, Int.negSucc 51),
  (1964, Int.negSucc 37), (1965, 38), (1967, Int.negSucc 37), (1969, Int.negSucc 87), (1971, 28), (1973, 88), (1975, Int.negSucc 103), (1977, Int.negSucc 87),
  (1979, Int.negSucc 23), (1981, 88), (1983, 24), (1984, Int.negSucc 6), (1987, 7), (1988, 45), (1991, Int.negSucc 44), (1992, 14),
  (1996, 72), (1999, Int.negSucc 57), (2001, 104), (2003, Int.negSucc 103), (2005, 48), (2007, Int.negSucc 47), (2008, 24), (2009, 152),
  (2010, Int.negSucc 135), (2011, 160), (2012, Int.negSucc 23), (2014, 136), (2015, Int.negSucc 311), (2016, Int.negSucc 121), (2017, 19), (2018, 26),
  (2019, Int.negSucc 18), (2020, Int.negSucc 45), (2021, 19), (2022, 26), (2023, Int.negSucc 18), (2024, 120), (2025, Int.negSucc 18), (2026, Int.negSucc 25)
]

def block11 : SparseRow.Row := [
  (2027, 19), (2028, Int.negSucc 109), (2029, 19), (2030, 26), (2031, Int.negSucc 18), (2032, 39), (2033, Int.negSucc 5), (2036, Int.negSucc 18),
  (2041, Int.negSucc 5), (2048, 56), (2051, 56), (2053, 512), (2054, 96), (2055, 112), (2056, Int.negSucc 151), (2059, Int.negSucc 151),
  (2061, 512), (2062, 96), (2063, 112), (2064, 38), (2066, 105), (2067, Int.negSucc 62), (2068, 14), (2070, Int.negSucc 90),
  (2071, 25), (2072, 64), (2074, 103), (2075, Int.negSucc 62), (2076, Int.negSucc 1), (2078, 103), (2079, Int.negSucc 24), (2081, 17),
  (2088, Int.negSucc 5), (2089, Int.negSucc 89), (2090, Int.negSucc 71), (2091, Int.negSucc 33), (2093, 19), (2094, 19), (2095, 19), (2096, Int.negSucc 407),
  (2097, 112), (2098, 192), (2099, Int.negSucc 351), (2100, 208), (2101, Int.negSucc 303), (2102, 152), (2103, 304), (2104, Int.negSucc 823),
  (2105, 208), (2106, 96), (2107, Int.negSucc 767), (2108, Int.negSucc 359), (2109, 152), (2111, Int.negSucc 455), (2112, Int.negSucc 139), (2113, Int.negSucc 327),
  (2114, 100), (2115, Int.negSucc 291), (2116, 12), (2117, Int.negSucc 175), (2118, Int.negSucc 51), (2119, Int.negSucc 139), (2120, 136), (2121, 324),
  (2122, Int.negSucc 95), (2123, 288), (2124, Int.negSucc 115), (2125, Int.negSucc 303), (2126, 76), (2127, Int.negSucc 267), (2128, 45), (2132, 45),
  (2137, 6), (2140, 46), (2141, Int.negSucc 5), (2144, 10), (2147, Int.negSucc 23), (2148, Int.negSucc 65), (2149, 76), (2150, Int.negSucc 75),
  (2151, Int.negSucc 23), (2160, Int.negSucc 25), (2161, Int.negSucc 85), (2162, 42), (2163, Int.negSucc 1), (2164, Int.negSucc 25), (2165, Int.negSucc 85), (2166, 42),
  (2167, Int.negSucc 1), (2168, 26), (2169, Int.negSucc 33), (2170, 94), (2171, Int.negSucc 53), (2172, 50), (2173, 110), (2174, Int.negSucc 17),
  (2175, Int.negSucc 21), (2177, Int.negSucc 44), (2178, Int.negSucc 44), (2179, Int.negSucc 44), (2181, Int.negSucc 44), (2182, Int.negSucc 44), (2183, Int.negSucc 44), (2184, 6),
  (2185, Int.negSucc 89), (2186, Int.negSucc 83), (2187, Int.negSucc 45), (2188, Int.negSucc 5), (2189, 44), (2190, 38), (2193, 38), (2194, 114),
  (2197, 38), (2198, 114), (2199, Int.negSucc 75), (2208, 246), (2209, Int.negSucc 37), (2210, Int.negSucc 51), (2211, 38), (2212, 218),
  (2213, Int.negSucc 37), (2214, Int.negSucc 51), (2215, 38), (2216, Int.negSucc 165), (2217, 38), (2218, 52), (2219, Int.negSucc 37), (2220, Int.negSucc 165)
]

def block12 : SparseRow.Row := [
  (2221, 38), (2222, 52), (2223, Int.negSucc 37), (2225, 17), (2226, 12), (2227, 57), (2229, 17), (2230, 12),
  (2231, 57), (2232, Int.negSucc 11), (2234, 12), (2236, 44), (2238, Int.negSucc 43), (2240, Int.negSucc 19), (2243, Int.negSucc 19), (2244, Int.negSucc 75),
  (2247, Int.negSucc 75), (2249, 256), (2250, 48), (2251, 56), (2252, 56), (2253, 256), (2254, 48), (2255, 112),
  (2257, 164), (2258, 19), (2259, 133), (2262, Int.negSucc 18), (2263, Int.negSucc 4), (2265, Int.negSucc 161), (2266, Int.negSucc 18), (2267, Int.negSucc 54),
  (2269, 64), (2270, Int.negSucc 18), (2271, 59), (2272, 19), (2278, 19), (2279, Int.negSucc 18), (2280, 44), (2284, 21),
  (2285, 38), (2288, Int.negSucc 207), (2289, Int.negSucc 479), (2290, Int.negSucc 95), (2291, 8), (2292, Int.negSucc 87), (2293, Int.negSucc 175), (2294, 272),
  (2295, 176), (2296, 112), (2297, 480), (2299, Int.negSucc 7), (2300, Int.negSucc 31), (2301, Int.negSucc 119), (2302, 328), (2303, 120)
]

end Binding5

end Brent.Paper2.ActualJacobianKernel
