import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding7

def block0 : SparseRow.Row := [
  (0, 116), (1, Int.negSucc 241), (2, Int.negSucc 121), (3, Int.negSucc 299), (4, 148), (5, Int.negSucc 273), (6, Int.negSucc 153), (7, Int.negSucc 331),
  (8, Int.negSucc 29), (9, 156), (10, 36), (11, 214), (12, 50), (13, Int.negSucc 175), (14, Int.negSucc 55), (15, Int.negSucc 233),
  (16, Int.negSucc 62), (20, 55), (24, Int.negSucc 96), (25, Int.negSucc 53), (29, Int.negSucc 53), (32, Int.negSucc 17), (33, 18), (35, Int.negSucc 17),
  (36, Int.negSucc 65), (37, 66), (39, Int.negSucc 65), (40, Int.negSucc 89), (41, 84), (42, 158), (43, Int.negSucc 141), (44, 6),
  (46, Int.negSucc 157), (47, 58), (48, Int.negSucc 73), (49, 8), (50, Int.negSucc 117), (51, Int.negSucc 7), (52, 158), (53, Int.negSucc 7),
  (54, 118), (55, 8), (56, 44), (57, Int.negSucc 7), (58, 118), (59, 8), (60, 160), (61, 8),
  (62, Int.negSucc 117), (63, Int.negSucc 7), (64, Int.negSucc 105), (65, Int.negSucc 84), (66, 21), (67, Int.negSucc 7), (68, 106), (69, 77),
  (70, Int.negSucc 20), (73, Int.negSucc 32), (75, Int.negSucc 32), (77, Int.negSucc 45), (79, Int.negSucc 45), (81, Int.negSucc 303), (82, Int.negSucc 31), (83, Int.negSucc 103),
  (84, Int.negSucc 167), (85, 304), (86, 32), (87, Int.negSucc 63), (88, Int.negSucc 147), (91, Int.negSucc 147), (92, 84), (95, 84),
  (96, Int.negSucc 32), (98, 24), (100, 33), (102, 18), (104, 33), (106, 3), (108, 33), (110, 69),
  (112, Int.negSucc 54), (114, 21), (115, Int.negSucc 20), (117, Int.negSucc 20), (120, Int.negSucc 54), (121, Int.negSucc 25), (122, 21), (123, Int.negSucc 20),
  (125, 50), (129, 504), (130, Int.negSucc 503), (132, 432), (135, 432), (137, Int.negSucc 367), (138, 368), (140, 432),
  (141, 400), (142, Int.negSucc 399), (143, 432), (144, Int.negSucc 15), (145, 142), (147, 210), (148, Int.negSucc 15), (149, 142),
  (150, 32), (151, 178), (152, 116), (153, 142), (154, 270), (155, 160), (156, 116), (157, 142),
  (158, 186), (159, 76), (160, Int.negSucc 28), (161, Int.negSucc 33), (162, Int.negSucc 29), (163, 25), (164, 80), (165, Int.negSucc 24),
  (166, Int.negSucc 79), (167, Int.negSucc 24), (168, Int.negSucc 3), (169, Int.negSucc 117), (170, Int.negSucc 117), (171, Int.negSucc 87), (173, 49), (175, 59)
]

def block1 : SparseRow.Row := [
  (176, Int.negSucc 215), (177, 24), (178, 110), (179, Int.negSucc 433), (180, Int.negSucc 215), (181, 24), (182, Int.negSucc 141), (183, Int.negSucc 181),
  (186, Int.negSucc 101), (187, 186), (190, Int.negSucc 65), (191, 150), (192, 32), (193, 42), (194, 294), (195, Int.negSucc 83),
  (196, Int.negSucc 115), (197, Int.negSucc 125), (198, Int.negSucc 377), (199, 168), (200, Int.negSucc 53), (201, Int.negSucc 43), (202, 208), (203, 2),
  (204, Int.negSucc 17), (205, Int.negSucc 7), (206, 244), (207, Int.negSucc 33), (209, Int.negSucc 86), (210, Int.negSucc 33), (211, Int.negSucc 33), (213, Int.negSucc 86),
  (214, Int.negSucc 33), (215, Int.negSucc 33), (216, 33), (218, Int.negSucc 32), (219, Int.negSucc 32), (220, Int.negSucc 95), (222, 96), (223, 96),
  (227, 160), (231, Int.negSucc 91), (233, 42), (234, 126), (237, 42), (238, 126), (239, Int.negSucc 47), (240, 126),
  (241, 84), (242, Int.negSucc 235), (243, 58), (244, Int.negSucc 209), (245, Int.negSucc 167), (246, 320), (247, Int.negSucc 141), (248, Int.negSucc 95),
  (249, Int.negSucc 53), (250, 206), (251, Int.negSucc 27), (252, Int.negSucc 107), (253, Int.negSucc 149), (254, Int.negSucc 1), (255, Int.negSucc 175), (260, Int.negSucc 105),
  (261, Int.negSucc 55), (262, 21), (263, 21), (268, Int.negSucc 105), (269, Int.negSucc 76), (270, 21), (276, 90), (279, Int.negSucc 15),
  (280, 2), (281, Int.negSucc 1), (282, 2), (284, 10), (285, Int.negSucc 99), (286, 100), (287, 16), (288, 25),
  (289, 71), (290, 25), (291, 97), (292, Int.negSucc 24), (293, Int.negSucc 70), (294, Int.negSucc 24), (295, Int.negSucc 54), (296, Int.negSucc 24),
  (297, Int.negSucc 70), (298, Int.negSucc 24), (299, Int.negSucc 69), (300, Int.negSucc 24), (301, Int.negSucc 70), (302, Int.negSucc 24), (303, Int.negSucc 3), (305, 8),
  (308, Int.negSucc 54), (310, 21), (311, Int.negSucc 20), (316, 55), (317, Int.negSucc 20), (318, Int.negSucc 20), (319, 21), (320, 432),
  (321, Int.negSucc 135), (322, 152), (323, 752), (325, 272), (327, Int.negSucc 271), (328, Int.negSucc 431), (330, Int.negSucc 151), (331, Int.negSucc 615),
  (333, 64), (335, Int.negSucc 63), (336, Int.negSucc 199), (337, Int.negSucc 189), (338, 62), (339, 148), (340, 116), (341, 106),
  (342, Int.negSucc 145), (343, Int.negSucc 63), (344, Int.negSucc 317), (345, Int.negSucc 307), (346, Int.negSucc 55), (347, 266), (348, 18), (349, 8)
]

def block2 : SparseRow.Row := [
  (350, Int.negSucc 243), (351, 34), (352, 26), (356, Int.negSucc 20), (359, 21), (363, 26), (364, 50), (367, Int.negSucc 49),
  (371, 126), (373, 42), (374, 126), (379, Int.negSucc 91), (381, 42), (382, 126), (383, 100), (385, 126),
  (386, Int.negSucc 185), (387, Int.negSucc 7), (389, Int.negSucc 125), (390, 186), (391, 8), (394, Int.negSucc 105), (395, Int.negSucc 105), (398, Int.negSucc 57),
  (399, Int.negSucc 57), (401, Int.negSucc 25), (403, Int.negSucc 41), (405, 10), (407, 42), (409, Int.negSucc 175), (410, Int.negSucc 109), (411, Int.negSucc 67),
  (412, Int.negSucc 109), (413, Int.negSucc 91), (415, 42), (417, 24), (418, Int.negSucc 123), (419, 76), (420, 34), (421, Int.negSucc 57),
  (422, 58), (423, 58), (424, 64), (425, 18), (427, 40), (428, 24), (429, 58), (430, 76),
  (433, Int.negSucc 3), (434, 59), (435, 4), (436, 100), (437, Int.negSucc 3), (438, 59), (439, 4), (440, 9),
  (441, Int.negSucc 3), (442, 59), (443, 4), (444, Int.negSucc 66), (445, 4), (446, Int.negSucc 58), (447, Int.negSucc 3), (448, Int.negSucc 45),
  (449, Int.negSucc 112), (450, Int.negSucc 58), (451, Int.negSucc 16), (453, Int.negSucc 20), (454, Int.negSucc 20), (455, Int.negSucc 20), (456, 46), (457, 265),
  (458, 211), (459, 169), (465, 608), (466, 64), (467, 208), (468, 232), (471, 232), (472, Int.negSucc 279),
  (473, 608), (474, 64), (475, Int.negSucc 71), (476, Int.negSucc 167), (479, Int.negSucc 167), (480, 78), (481, 68), (482, Int.negSucc 183),
  (483, Int.negSucc 25), (484, 6), (485, 16), (486, 268), (487, Int.negSucc 57), (488, Int.negSucc 107), (489, Int.negSucc 97), (490, 154),
  (491, 56), (492, 312), (493, 302), (494, 50), (495, Int.negSucc 259), (497, 8), (499, 8), (500, Int.negSucc 105),
  (501, Int.negSucc 76), (502, 21), (508, 106), (509, 56), (510, Int.negSucc 20), (511, Int.negSucc 20), (513, Int.negSucc 41), (514, Int.negSucc 125),
  (519, Int.negSucc 67), (521, 42), (522, 126), (523, 34), (527, Int.negSucc 15), (529, Int.negSucc 183), (530, Int.negSucc 141), (531, Int.negSucc 225),
  (533, Int.negSucc 25), (534, 52), (535, Int.negSucc 125), (536, Int.negSucc 83), (537, Int.negSucc 217), (538, Int.negSucc 57), (539, Int.negSucc 259), (540, Int.negSucc 99)
]

def block3 : SparseRow.Row := [
  (541, Int.negSucc 23), (542, 152), (543, Int.negSucc 123), (544, Int.negSucc 109), (547, 168), (548, 110), (553, Int.negSucc 193), (554, Int.negSucc 193),
  (555, Int.negSucc 57), (556, 110), (557, 42), (558, 42), (561, 48), (562, Int.negSucc 31), (563, Int.negSucc 73), (564, 58),
  (565, Int.negSucc 99), (567, 100), (568, Int.negSucc 69), (569, 118), (570, Int.negSucc 175), (572, Int.negSucc 41), (576, 33), (580, Int.negSucc 32),
  (582, Int.negSucc 41), (584, 33), (586, Int.negSucc 42), (588, 33), (590, Int.negSucc 24), (592, 196), (593, 87), (594, Int.negSucc 161),
  (595, Int.negSucc 161), (596, Int.negSucc 20), (598, 21), (599, 21), (600, Int.negSucc 43), (601, Int.negSucc 86), (602, 10), (603, 10),
  (608, Int.negSucc 431), (611, Int.negSucc 431), (613, Int.negSucc 231), (614, 232), (616, Int.negSucc 431), (617, 280), (618, Int.negSucc 279), (619, Int.negSucc 431),
  (621, 168), (622, Int.negSucc 167), (624, 66), (626, Int.negSucc 3), (628, 66), (630, 48), (632, Int.negSucc 65), (634, Int.negSucc 165),
  (636, Int.negSucc 65), (638, Int.negSucc 165), (640, Int.negSucc 54), (642, 55), (644, Int.negSucc 54), (646, 55), (648, Int.negSucc 88), (649, 28),
  (650, 72), (651, 63), (653, Int.negSucc 27), (654, 17), (655, Int.negSucc 62), (656, 216), (659, 216), (660, 216),
  (661, Int.negSucc 167), (662, 168), (663, 216), (672, Int.negSucc 127), (675, 8), (676, Int.negSucc 209), (678, 76), (680, 135),
  (682, 23), (683, Int.negSucc 7), (684, Int.negSucc 210), (686, 75), (688, 4), (689, 75), (690, 21), (691, Int.negSucc 20),
  (692, Int.negSucc 24), (694, 25), (695, 25), (697, 21), (700, Int.negSucc 45), (701, 50), (702, 25), (703, 25),
  (704, 236), (705, 172), (706, Int.negSucc 339), (707, 300), (708, 164), (709, 516), (710, Int.negSucc 379), (711, 468),
  (712, 100), (713, Int.negSucc 371), (714, 540), (715, 36), (716, 668), (717, 812), (718, Int.negSucc 275), (719, 572),
  (720, 204), (721, 162), (722, Int.negSucc 313), (723, 136), (724, Int.negSucc 287), (725, Int.negSucc 245), (726, 398), (727, Int.negSucc 219),
  (728, 86), (729, 44), (730, Int.negSucc 195), (731, 18), (732, Int.negSucc 385), (733, Int.negSucc 343), (734, 496), (735, Int.negSucc 317)
]

def block4 : SparseRow.Row := [
  (739, 26), (740, Int.negSucc 20), (743, 21), (744, 152), (747, Int.negSucc 177), (753, 90), (754, Int.negSucc 89), (755, Int.negSucc 15),
  (756, 58), (757, Int.negSucc 57), (758, 58), (760, Int.negSucc 69), (761, 160), (762, Int.negSucc 159), (763, Int.negSucc 15), (764, Int.negSucc 41),
  (765, 42), (766, Int.negSucc 41), (768, Int.negSucc 55), (769, Int.negSucc 187), (770, 118), (771, Int.negSucc 101), (772, Int.negSucc 87), (773, Int.negSucc 155),
  (774, 118), (775, Int.negSucc 101), (776, Int.negSucc 29), (777, Int.negSucc 121), (778, Int.negSucc 117), (779, Int.negSucc 117), (780, 54), (781, Int.negSucc 37),
  (782, Int.negSucc 117), (783, Int.negSucc 117), (785, 29), (786, 33), (787, 88), (789, 53), (790, 4), (791, 59),
  (792, 25), (793, 8), (794, 8), (795, Int.negSucc 24), (796, 96), (797, Int.negSucc 49), (798, Int.negSucc 120), (799, Int.negSucc 24),
  (800, 236), (801, 84), (802, 64), (803, 172), (804, Int.negSucc 267), (805, 84), (806, Int.negSucc 187), (807, Int.negSucc 79),
  (808, Int.negSucc 47), (809, 220), (811, 88), (812, 24), (813, 220), (814, 36), (815, 124), (816, 184),
  (817, Int.negSucc 309), (818, Int.negSucc 189), (819, Int.negSucc 367), (820, 132), (821, Int.negSucc 257), (822, Int.negSucc 137), (823, Int.negSucc 315), (824, Int.negSucc 13),
  (825, 140), (826, 20), (827, 198), (828, Int.negSucc 13), (829, 140), (830, 20), (831, 198), (836, Int.negSucc 16),
  (837, 28), (839, 63), (844, Int.negSucc 37), (845, 28), (846, 21), (847, 63), (852, 106), (853, Int.negSucc 99),
  (854, Int.negSucc 157), (855, 158), (856, 2), (857, Int.negSucc 1), (859, 2), (860, Int.negSucc 5), (862, 158), (863, Int.negSucc 57),
  (866, Int.negSucc 141), (867, Int.negSucc 41), (868, Int.negSucc 151), (869, Int.negSucc 57), (870, 204), (871, Int.negSucc 157), (872, 100), (873, Int.negSucc 69),
  (874, 42), (875, Int.negSucc 27), (876, 52), (877, Int.negSucc 159), (878, Int.negSucc 103), (879, Int.negSucc 59), (880, 10), (881, 142),
  (882, 58), (883, 100), (884, Int.negSucc 201), (885, Int.negSucc 85), (886, 100), (887, 26), (888, 184), (889, Int.negSucc 251),
  (890, Int.negSucc 251), (891, Int.negSucc 209), (892, Int.negSucc 243), (893, Int.negSucc 85), (894, 142), (895, 26), (897, 42), (898, Int.negSucc 31)
]

def block5 : SparseRow.Row := [
  (899, Int.negSucc 9), (900, Int.negSucc 121), (901, 74), (903, Int.negSucc 15), (904, Int.negSucc 1), (905, Int.negSucc 39), (906, 48), (907, Int.negSucc 7),
  (908, 22), (909, 26), (910, Int.negSucc 91), (911, 8), (912, 246), (913, Int.negSucc 119), (914, Int.negSucc 99), (915, 78),
  (916, 194), (917, Int.negSucc 67), (918, Int.negSucc 151), (919, 26), (920, Int.negSucc 75), (921, Int.negSucc 49), (922, 270), (923, 92),
  (924, Int.negSucc 75), (925, Int.negSucc 49), (926, 270), (927, 92), (928, Int.negSucc 7), (930, 8), (932, 21), (933, Int.negSucc 27),
  (934, Int.negSucc 3), (935, Int.negSucc 62), (941, 28), (942, Int.negSucc 16), (943, 63), (945, Int.negSucc 41), (946, Int.negSucc 33), (950, 68),
  (953, 42), (958, 16), (960, 66), (962, 432), (964, Int.negSucc 65), (966, Int.negSucc 515), (968, Int.negSucc 65), (970, Int.negSucc 401),
  (972, 66), (974, 198), (977, Int.negSucc 62), (979, Int.negSucc 62), (981, 55), (983, 55), (984, Int.negSucc 105), (985, Int.negSucc 173),
  (986, 21), (987, Int.negSucc 96), (988, Int.negSucc 105), (989, Int.negSucc 76), (990, 21), (993, Int.negSucc 35), (994, 36), (997, Int.negSucc 131),
  (998, 132), (1000, Int.negSucc 215), (1003, Int.negSucc 215), (1004, 216), (1005, Int.negSucc 167), (1006, 168), (1007, 216), (1009, 26),
  (1010, 304), (1011, Int.negSucc 109), (1012, Int.negSucc 67), (1013, Int.negSucc 167), (1014, Int.negSucc 109), (1015, 210), (1016, Int.negSucc 33), (1017, Int.negSucc 57),
  (1018, 270), (1019, Int.negSucc 25), (1020, Int.negSucc 65), (1021, Int.negSucc 267), (1022, Int.negSucc 107), (1023, 310), (1024, 2), (1025, Int.negSucc 91),
  (1026, Int.negSucc 91), (1027, Int.negSucc 59), (1028, Int.negSucc 17), (1029, Int.negSucc 91), (1030, Int.negSucc 91), (1031, Int.negSucc 91), (1032, 26), (1033, Int.negSucc 167),
  (1034, Int.negSucc 167), (1035, Int.negSucc 83), (1036, 110), (1037, 142), (1038, 142), (1040, 42), (1042, Int.negSucc 83), (1047, 126),
  (1048, 42), (1050, Int.negSucc 9), (1051, 144), (1054, Int.negSucc 99), (1055, 126), (1056, Int.negSucc 24), (1057, Int.negSucc 70), (1058, Int.negSucc 24),
  (1059, 25), (1060, 25), (1061, 71), (1062, 25), (1063, Int.negSucc 66), (1064, Int.negSucc 24), (1065, Int.negSucc 70), (1066, Int.negSucc 24),
  (1067, Int.negSucc 17), (1068, Int.negSucc 24), (1069, Int.negSucc 70), (1070, Int.negSucc 24), (1076, Int.negSucc 72), (1077, Int.negSucc 86), (1078, 39), (1079, 39)
]

def block6 : SparseRow.Row := [
  (1084, Int.negSucc 51), (1085, Int.negSucc 86), (1086, 18), (1087, 18), (1092, 432), (1094, 152), (1095, 616), (1097, 8),
  (1099, Int.negSucc 7), (1100, Int.negSucc 431), (1101, 400), (1102, Int.negSucc 151), (1103, Int.negSucc 1015), (1104, Int.negSucc 91), (1105, Int.negSucc 33), (1106, 254),
  (1107, 76), (1108, 8), (1109, 118), (1110, Int.negSucc 337), (1111, Int.negSucc 159), (1112, Int.negSucc 177), (1113, 52), (1114, 168),
  (1115, Int.negSucc 9), (1116, Int.negSucc 141), (1117, 16), (1118, 204), (1119, 26), (1120, 34), (1121, 87), (1124, Int.negSucc 41),
  (1125, Int.negSucc 86), (1126, 8), (1127, 8), (1128, Int.negSucc 32), (1130, 33), (1131, 33), (1132, Int.negSucc 45), (1134, 46),
  (1135, 46), (1137, 42), (1138, Int.negSucc 83), (1141, Int.negSucc 41), (1146, Int.negSucc 73), (1150, 42), (1153, Int.negSucc 15), (1154, 160),
  (1155, Int.negSucc 143), (1157, 16), (1158, Int.negSucc 159), (1159, 144), (1160, 14), (1161, 40), (1162, 170), (1163, 24),
  (1164, Int.negSucc 33), (1165, Int.negSucc 7), (1166, 170), (1167, 24), (1169, Int.negSucc 9), (1171, Int.negSucc 41), (1173, Int.negSucc 9), (1175, Int.negSucc 41),
  (1176, 84), (1177, Int.negSucc 259), (1178, Int.negSucc 193), (1179, Int.negSucc 151), (1180, 68), (1181, 234), (1182, 42), (1185, 34),
  (1186, Int.negSucc 67), (1187, 126), (1188, Int.negSucc 33), (1190, 34), (1191, Int.negSucc 91), (1192, Int.negSucc 63), (1193, 40), (1194, Int.negSucc 5),
  (1195, 24), (1196, Int.negSucc 23), (1198, 134), (1200, Int.negSucc 75), (1201, Int.negSucc 49), (1202, 270), (1203, 92), (1204, 124),
  (1205, Int.negSucc 249), (1206, 470), (1207, 292), (1208, Int.negSucc 57), (1209, Int.negSucc 67), (1210, 288), (1211, 110), (1212, Int.negSucc 57),
  (1213, 184), (1214, Int.negSucc 403), (1215, Int.negSucc 225), (1217, Int.negSucc 62), (1218, Int.negSucc 62), (1219, Int.negSucc 62), (1221, 55), (1222, 55),
  (1223, 55), (1224, Int.negSucc 45), (1225, Int.negSucc 192), (1226, Int.negSucc 138), (1227, Int.negSucc 96), (1228, Int.negSucc 45), (1229, Int.negSucc 95), (1230, Int.negSucc 41),
  (1234, 18), (1238, 66), (1241, Int.negSucc 41), (1242, 84), (1245, 42), (1248, 42), (1249, Int.negSucc 219), (1251, Int.negSucc 109),
  (1252, 42), (1253, Int.negSucc 103), (1255, Int.negSucc 109), (1256, 42), (1257, Int.negSucc 169), (1259, Int.negSucc 109), (1260, 42), (1261, Int.negSucc 1)
]

def block7 : SparseRow.Row := [
  (1263, Int.negSucc 109), (1267, Int.negSucc 83), (1271, Int.negSucc 83), (1273, Int.negSucc 32), (1274, Int.negSucc 32), (1277, 96), (1278, 96), (1280, 320),
  (1282, 320), (1284, Int.negSucc 183), (1286, Int.negSucc 183), (1289, 136), (1290, Int.negSucc 67), (1291, 204), (1292, Int.negSucc 95), (1293, 136),
  (1294, Int.negSucc 163), (1295, 204), (1296, Int.negSucc 99), (1297, Int.negSucc 25), (1298, Int.negSucc 129), (1299, Int.negSucc 307), (1300, 16), (1301, Int.negSucc 141),
  (1302, Int.negSucc 129), (1303, Int.negSucc 307), (1304, Int.negSucc 247), (1305, 248), (1306, 42), (1307, 42), (1308, 284), (1309, Int.negSucc 283),
  (1310, Int.negSucc 109), (1311, Int.negSucc 109), (1312, Int.negSucc 15), (1314, Int.negSucc 41), (1318, 42), (1320, Int.negSucc 83), (1321, Int.negSucc 217), (1322, Int.negSucc 109),
  (1323, Int.negSucc 67), (1325, Int.negSucc 107), (1327, 42), (1328, 58), (1329, 24), (1330, 50), (1331, 34), (1332, 82),
  (1334, 26), (1335, 58), (1336, 24), (1338, Int.negSucc 307), (1339, 100), (1340, Int.negSucc 23), (1342, 208), (1344, Int.negSucc 153),
  (1345, 280), (1346, 160), (1347, 338), (1348, 70), (1349, Int.negSucc 195), (1350, Int.negSucc 75), (1351, Int.negSucc 253), (1352, 100),
  (1353, Int.negSucc 225), (1354, Int.negSucc 105), (1355, Int.negSucc 283), (1356, Int.negSucc 31), (1357, Int.negSucc 93), (1358, 26), (1359, Int.negSucc 151), (1360, 55),
  (1362, Int.negSucc 20), (1363, 21), (1364, Int.negSucc 54), (1365, 8), (1366, 21), (1367, Int.negSucc 20), (1369, 33), (1373, 46),
  (1377, 6), (1378, Int.negSucc 157), (1379, 52), (1380, 84), (1381, Int.negSucc 89), (1382, 158), (1383, 32), (1384, 74),
  (1385, Int.negSucc 73), (1387, 74), (1388, Int.negSucc 41), (1389, 42), (1391, Int.negSucc 41), (1392, Int.negSucc 49), (1393, Int.negSucc 141), (1394, Int.negSucc 49),
  (1395, Int.negSucc 355), (1396, Int.negSucc 49), (1397, Int.negSucc 141), (1398, Int.negSucc 49), (1399, Int.negSucc 239), (1400, Int.negSucc 49), (1401, Int.negSucc 141), (1402, Int.negSucc 49),
  (1403, Int.negSucc 305), (1404, Int.negSucc 49), (1405, Int.negSucc 141), (1406, Int.negSucc 49), (1407, Int.negSucc 137), (1409, 55), (1410, 55), (1413, 55),
  (1414, 55), (1417, 89), (1418, 89), (1419, 84), (1423, Int.negSucc 83), (1424, 216), (1425, 168), (1426, 76),
  (1427, 140), (1428, 216), (1430, 76), (1431, 308), (1440, 42), (1441, 118), (1443, Int.negSucc 109), (1444, Int.negSucc 41)
]

def block8 : SparseRow.Row := [
  (1445, Int.negSucc 201), (1447, 110), (1448, 42), (1451, Int.negSucc 109), (1452, Int.negSucc 41), (1453, Int.negSucc 299), (1455, 110), (1456, Int.negSucc 23),
  (1459, 50), (1460, 16), (1463, Int.negSucc 41), (1464, Int.negSucc 32), (1467, 33), (1468, Int.negSucc 45), (1471, 46), (1473, Int.negSucc 135),
  (1474, 68), (1475, Int.negSucc 203), (1476, Int.negSucc 167), (1477, 136), (1478, Int.negSucc 235), (1479, 204), (1480, Int.negSucc 147), (1482, Int.negSucc 147),
  (1484, 84), (1486, 84), (1488, 116), (1489, 26), (1490, 420), (1491, Int.negSucc 109), (1492, Int.negSucc 99), (1493, Int.negSucc 251),
  (1494, Int.negSucc 141), (1495, 294), (1496, Int.negSucc 185), (1497, 74), (1498, Int.negSucc 489), (1499, 10), (1500, Int.negSucc 117), (1501, 152),
  (1502, Int.negSucc 75), (1503, Int.negSucc 193), (1504, Int.negSucc 107), (1505, 276), (1506, 176), (1507, 234), (1508, Int.negSucc 319), (1509, Int.negSucc 203),
  (1510, 218), (1511, Int.negSucc 91), (1512, Int.negSucc 183), (1513, 252), (1514, 252), (1515, 210), (1516, 370), (1517, 112),
  (1518, Int.negSucc 267), (1522, Int.negSucc 149), (1523, 34), (1524, 42), (1526, 66), (1527, Int.negSucc 91), (1530, 168), (1531, Int.negSucc 17),
  (1532, Int.negSucc 41), (1534, Int.negSucc 57), (1536, Int.negSucc 55), (1537, Int.negSucc 97), (1538, Int.negSucc 53), (1539, Int.negSucc 123), (1540, Int.negSucc 27), (1541, 14),
  (1542, 138), (1543, 40), (1544, 2), (1545, 44), (1546, 108), (1547, 70), (1548, Int.negSucc 129), (1549, Int.negSucc 87),
  (1550, 240), (1551, Int.negSucc 61), (1552, Int.negSucc 54), (1554, 21), (1555, Int.negSucc 20), (1556, Int.negSucc 54), (1558, 21), (1559, Int.negSucc 20),
  (1561, Int.negSucc 32), (1565, 96), (1568, 160), (1569, Int.negSucc 159), (1570, 160), (1572, Int.negSucc 91), (1573, 92), (1574, Int.negSucc 91),
  (1577, 90), (1578, Int.negSucc 89), (1579, Int.negSucc 15), (1580, Int.negSucc 47), (1581, 138), (1582, Int.negSucc 137), (1583, Int.negSucc 15), (1584, Int.negSucc 15),
  (1585, 142), (1586, Int.negSucc 209), (1588, 16), (1589, Int.negSucc 141), (1590, 210), (1592, 116), (1593, 142), (1594, 280),
  (1595, 118), (1596, Int.negSucc 115), (1597, Int.negSucc 141), (1598, 8), (1599, 98), (1600, 34), (1601, 21), (1602, 25),
  (1603, Int.negSucc 37), (1604, Int.negSucc 24), (1605, 80), (1606, 25), (1607, 80), (1609, Int.negSucc 3), (1610, Int.negSucc 3), (1611, Int.negSucc 33)
]

def block9 : SparseRow.Row := [
  (1612, Int.negSucc 126), (1613, Int.negSucc 9), (1614, 25), (1615, 92), (1617, Int.negSucc 35), (1618, Int.negSucc 39), (1619, 160), (1621, Int.negSucc 131),
  (1622, 124), (1623, Int.negSucc 75), (1624, Int.negSucc 215), (1625, 8), (1626, 32), (1627, Int.negSucc 339), (1628, 216), (1629, Int.negSucc 7),
  (1631, 308), (1633, Int.negSucc 15), (1634, 60), (1635, Int.negSucc 43), (1637, Int.negSucc 15), (1638, 176), (1639, Int.negSucc 159), (1640, Int.negSucc 49),
  (1641, Int.negSucc 23), (1642, 238), (1643, Int.negSucc 43), (1644, Int.negSucc 17), (1645, Int.negSucc 43), (1646, Int.negSucc 201), (1647, 8), (1650, 42),
  (1654, 42), (1656, 168), (1657, 302), (1658, 194), (1659, 152), (1660, Int.negSucc 141), (1661, Int.negSucc 149), (1662, Int.negSucc 41),
  (1665, Int.negSucc 23), (1666, 58), (1667, 16), (1668, Int.negSucc 23), (1670, 134), (1671, Int.negSucc 107), (1672, 34), (1674, Int.negSucc 33),
  (1676, Int.negSucc 33), (1678, 34), (1680, Int.negSucc 409), (1681, 284), (1682, Int.negSucc 63), (1683, Int.negSucc 241), (1684, Int.negSucc 293), (1685, 168),
  (1686, 52), (1687, Int.negSucc 125), (1688, Int.negSucc 359), (1689, 234), (1690, Int.negSucc 13), (1691, Int.negSucc 191), (1692, Int.negSucc 191), (1693, 66),
  (1694, 154), (1695, Int.negSucc 23), (1699, Int.negSucc 83), (1701, Int.negSucc 20), (1702, Int.negSucc 20), (1705, Int.negSucc 25), (1706, Int.negSucc 25), (1707, Int.negSucc 83),
  (1709, 50), (1710, 50), (1714, 126), (1717, Int.negSucc 41), (1722, Int.negSucc 91), (1725, Int.negSucc 41), (1726, 100), (1728, 21),
  (1729, Int.negSucc 8), (1731, Int.negSucc 54), (1732, 21), (1733, 91), (1735, Int.negSucc 54), (1736, 21), (1739, Int.negSucc 54), (1740, Int.negSucc 20),
  (1741, Int.negSucc 57), (1743, 55), (1748, Int.negSucc 45), (1749, Int.negSucc 120), (1750, Int.negSucc 66), (1751, Int.negSucc 24), (1756, Int.negSucc 45), (1757, Int.negSucc 141),
  (1758, Int.negSucc 87), (1759, Int.negSucc 45), (1764, 400), (1765, 272), (1766, 264), (1767, 408), (1768, 8), (1770, 8),
  (1773, Int.negSucc 271), (1774, 136), (1775, Int.negSucc 407), (1777, 41), (1778, Int.negSucc 20), (1779, 170), (1780, 50), (1781, 283),
  (1782, 21), (1783, Int.negSucc 321), (1786, Int.negSucc 20), (1787, 77), (1788, Int.negSucc 49), (1789, Int.negSucc 199), (1790, Int.negSucc 20), (1791, 205),
  (1792, Int.negSucc 24), (1793, 21), (1794, 21), (1795, 21), (1796, 21), (1797, Int.negSucc 31), (1800, Int.negSucc 24), (1801, 21)
]

def block10 : SparseRow.Row := [
  (1802, 21), (1803, 21), (1804, Int.negSucc 116), (1805, Int.negSucc 166), (1806, Int.negSucc 41), (1808, Int.negSucc 831), (1809, 928), (1810, Int.negSucc 591),
  (1811, Int.negSucc 727), (1812, 368), (1813, 392), (1814, 376), (1815, Int.negSucc 839), (1816, Int.negSucc 775), (1817, 864), (1818, Int.negSucc 535),
  (1819, Int.negSucc 663), (1820, Int.negSucc 335), (1821, Int.negSucc 423), (1822, Int.negSucc 743), (1823, 1272), (1824, 21), (1825, Int.negSucc 105), (1827, Int.negSucc 54),
  (1828, 21), (1829, Int.negSucc 121), (1831, Int.negSucc 54), (1832, Int.negSucc 20), (1833, 63), (1835, 55), (1836, 21), (1837, Int.negSucc 72),
  (1839, Int.negSucc 54), (1840, Int.negSucc 7), (1845, 54), (1852, 21), (1853, Int.negSucc 53), (1857, Int.negSucc 271), (1858, 136), (1859, Int.negSucc 407),
  (1860, Int.negSucc 271), (1862, Int.negSucc 271), (1864, 136), (1865, 272), (1867, 408), (1868, Int.negSucc 63), (1870, Int.negSucc 63), (1872, Int.negSucc 131),
  (1874, Int.negSucc 117), (1875, 102), (1876, 132), (1878, 118), (1879, Int.negSucc 101), (1880, 18), (1881, 102), (1882, 118),
  (1883, 118), (1884, 270), (1885, 114), (1886, Int.negSucc 117), (1887, Int.negSucc 117), (1888, 99), (1890, 4), (1891, Int.negSucc 68),
  (1892, Int.negSucc 130), (1894, 25), (1895, 106), (1896, Int.negSucc 7), (1897, Int.negSucc 24), (1898, Int.negSucc 24), (1899, 8), (1901, 96),
  (1902, 25), (1903, 71), (1904, 356), (1905, Int.negSucc 219), (1906, 172), (1907, 48), (1908, Int.negSucc 355), (1909, 220),
  (1910, Int.negSucc 87), (1911, Int.negSucc 131), (1912, Int.negSucc 63), (1913, Int.negSucc 83), (1914, Int.negSucc 167), (1915, 104), (1917, 84), (1918, 136),
  (1919, Int.negSucc 135), (1921, Int.negSucc 125), (1922, Int.negSucc 5), (1923, Int.negSucc 183), (1924, Int.negSucc 115), (1925, Int.negSucc 9), (1926, 110), (1927, Int.negSucc 67),
  (1928, Int.negSucc 49), (1929, Int.negSucc 75), (1930, 44), (1931, Int.negSucc 133), (1932, Int.negSucc 217), (1933, 92), (1934, 212), (1935, 34),
  (1937, Int.negSucc 91), (1938, Int.negSucc 91), (1939, Int.negSucc 83), (1941, Int.negSucc 20), (1942, Int.negSucc 20), (1945, 244), (1946, 244), (1947, 84),
  (1953, 6), (1954, Int.negSucc 157), (1955, 52), (1956, 58), (1957, Int.negSucc 57), (1959, 58), (1960, Int.negSucc 69), (1961, 76),
  (1962, Int.negSucc 157), (1963, Int.negSucc 17), (1964, Int.negSucc 41), (1965, 42), (1967, Int.negSucc 41), (1968, Int.negSucc 49), (1969, Int.negSucc 141), (1970, Int.negSucc 49)
]

def block11 : SparseRow.Row := [
  (1971, Int.negSucc 147), (1972, 50), (1973, 142), (1974, 50), (1975, 64), (1976, Int.negSucc 49), (1977, Int.negSucc 141), (1978, Int.negSucc 49),
  (1979, Int.negSucc 265), (1980, 50), (1981, 142), (1982, 50), (1983, Int.negSucc 33), (1984, Int.negSucc 62), (1987, 63), (1988, 55),
  (1991, Int.negSucc 54), (1992, 26), (1996, 123), (1999, Int.negSucc 96), (2001, 36), (2003, Int.negSucc 35), (2005, 132), (2007, Int.negSucc 131),
  (2008, 216), (2009, 168), (2010, 76), (2011, 140), (2012, Int.negSucc 215), (2014, Int.negSucc 75), (2015, Int.negSucc 307), (2016, Int.negSucc 172),
  (2017, Int.negSucc 3), (2018, 59), (2019, 4), (2020, Int.negSucc 188), (2021, Int.negSucc 3), (2022, 59), (2023, 4), (2024, 130),
  (2025, 4), (2026, Int.negSucc 58), (2027, Int.negSucc 3), (2028, Int.negSucc 139), (2029, Int.negSucc 3), (2030, 59), (2031, 4), (2032, 26),
  (2033, Int.negSucc 53), (2036, Int.negSucc 20), (2041, Int.negSucc 53), (2044, 50), (2048, 504), (2051, 504), (2053, 608), (2054, 64),
  (2055, 208), (2056, Int.negSucc 367), (2059, Int.negSucc 367), (2060, 400), (2061, 608), (2062, 64), (2063, 608), (2064, 17),
  (2066, 245), (2067, 8), (2068, 51), (2070, Int.negSucc 168), (2072, Int.negSucc 23), (2074, 152), (2075, 8), (2076, 32),
  (2078, 52), (2080, Int.negSucc 24), (2081, 28), (2085, Int.negSucc 24), (2088, Int.negSucc 78), (2089, Int.negSucc 259), (2090, Int.negSucc 172), (2091, Int.negSucc 130),
  (2093, 46), (2094, 21), (2095, 21), (2096, 128), (2097, 208), (2098, Int.negSucc 71), (2099, 432), (2100, 272),
  (2101, Int.negSucc 135), (2102, Int.negSucc 31), (2103, 336), (2104, 184), (2105, 272), (2106, 264), (2107, 88), (2108, Int.negSucc 239),
  (2109, 168), (2111, Int.negSucc 303), (2112, Int.negSucc 359), (2113, Int.negSucc 401), (2114, 250), (2115, Int.negSucc 427), (2116, Int.negSucc 391), (2117, Int.negSucc 433),
  (2118, 282), (2119, Int.negSucc 459), (2120, 274), (2121, 316), (2122, Int.negSucc 163), (2123, 342), (2124, Int.negSucc 293), (2125, Int.negSucc 335),
  (2126, 184), (2127, Int.negSucc 361), (2128, 55), (2132, 55), (2137, 54), (2140, 89), (2141, Int.negSucc 53), (2144, 90),
  (2147, Int.negSucc 15), (2148, 6), (2149, 84), (2150, Int.negSucc 83), (2151, Int.negSucc 15), (2160, Int.negSucc 183), (2161, Int.negSucc 173), (2162, 78)
]

def block12 : SparseRow.Row := [
  (2163, 132), (2164, 16), (2165, 26), (2166, 278), (2167, Int.negSucc 67), (2168, Int.negSucc 165), (2169, Int.negSucc 155), (2170, 96),
  (2171, 114), (2172, 50), (2173, 40), (2174, Int.negSucc 211), (2175, 2), (2177, Int.negSucc 54), (2178, Int.negSucc 54), (2179, Int.negSucc 54),
  (2181, Int.negSucc 54), (2182, Int.negSucc 54), (2183, Int.negSucc 54), (2184, Int.negSucc 45), (2185, Int.negSucc 184), (2186, Int.negSucc 130), (2187, Int.negSucc 88), (2188, 46),
  (2189, 96), (2190, 42), (2193, 42), (2194, 126), (2197, 42), (2198, 126), (2199, Int.negSucc 83), (2208, 214),
  (2209, 8), (2210, Int.negSucc 117), (2211, Int.negSucc 7), (2212, 162), (2213, 8), (2214, Int.negSucc 117), (2215, Int.negSucc 7), (2216, Int.negSucc 43),
  (2217, Int.negSucc 7), (2218, 118), (2219, 8), (2220, Int.negSucc 43), (2221, Int.negSucc 7), (2222, 118), (2223, 8), (2225, 28),
  (2226, Int.negSucc 16), (2227, 63), (2229, 28), (2230, Int.negSucc 16), (2231, 63), (2232, Int.negSucc 32), (2234, 33), (2236, 96),
  (2238, Int.negSucc 95), (2240, 320), (2243, 320), (2244, Int.negSucc 183), (2247, Int.negSucc 183), (2249, 304), (2250, 32), (2251, 104),
  (2252, Int.negSucc 95), (2253, 304), (2254, 32), (2255, 8), (2257, 126), (2258, 21), (2259, 97), (2260, Int.negSucc 49),
  (2262, Int.negSucc 20), (2263, 55), (2265, Int.negSucc 132), (2266, Int.negSucc 20), (2267, Int.negSucc 119), (2268, Int.negSucc 49), (2269, 1), (2270, Int.negSucc 20),
  (2271, 56), (2272, Int.negSucc 28), (2273, 25), (2274, 25), (2275, 25), (2278, 21), (2279, Int.negSucc 20), (2280, 21),
  (2281, Int.negSucc 24), (2282, Int.negSucc 24), (2283, Int.negSucc 24), (2284, 14), (2285, 17), (2288, Int.negSucc 71), (2289, Int.negSucc 319), (2290, Int.negSucc 63),
  (2291, Int.negSucc 127), (2292, Int.negSucc 391), (2293, 216), (2294, Int.negSucc 151), (2295, Int.negSucc 15), (2296, 408), (2297, 520), (2299, 328),
  (2300, 112), (2301, Int.negSucc 79), (2302, 352), (2303, 280)
]

end Binding7

end Brent.Paper2.ActualJacobianKernel
