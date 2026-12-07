import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions

/-! Exact sparse blocks from the original decoder; no dense checkpoints. -/
namespace Brent.Paper2.ActualJacobianKernel

set_option Elab.async false
set_option maxRecDepth 1000000

namespace Binding8

def block0 : SparseRow.Row := [
  (0, Int.negSucc 227), (1, 136), (2, Int.negSucc 353), (3, 190), (4, 236), (5, Int.negSucc 327), (6, Int.negSucc 817), (7, Int.negSucc 273),
  (9, 92), (10, 582), (11, 38), (12, Int.negSucc 359), (13, 268), (14, Int.negSucc 221), (15, 322), (16, Int.negSucc 125),
  (20, Int.negSucc 9), (24, 66), (25, Int.negSucc 7), (26, 20), (29, Int.negSucc 7), (30, 20), (32, Int.negSucc 115), (33, 116),
  (35, Int.negSucc 115), (36, Int.negSucc 291), (37, 292), (39, Int.negSucc 291), (40, Int.negSucc 79), (41, Int.negSucc 111), (42, 216), (43, Int.negSucc 23),
  (44, 192), (46, Int.negSucc 215), (47, 136), (48, Int.negSucc 747), (49, 76), (50, Int.negSucc 175), (51, Int.negSucc 75), (52, 636),
  (53, Int.negSucc 75), (54, 176), (55, 76), (56, 248), (57, Int.negSucc 75), (58, 176), (59, 76), (60, Int.negSucc 839),
  (61, 76), (62, Int.negSucc 175), (63, Int.negSucc 75), (64, Int.negSucc 121), (65, Int.negSucc 189), (66, Int.negSucc 7), (67, Int.negSucc 135), (68, 122),
  (69, 54), (70, 8), (73, Int.negSucc 135), (75, Int.negSucc 135), (77, Int.negSucc 141), (79, Int.negSucc 141), (81, 152), (82, Int.negSucc 183),
  (83, 112), (84, 224), (85, Int.negSucc 151), (86, 184), (87, 112), (88, Int.negSucc 895), (91, Int.negSucc 895), (92, Int.negSucc 191),
  (95, Int.negSucc 191), (96, Int.negSucc 135), (98, 313), (99, Int.negSucc 34), (100, 136), (102, Int.negSucc 368), (103, 35), (104, 136),
  (106, Int.negSucc 658), (107, 35), (108, 136), (110, Int.negSucc 626), (111, 35), (112, Int.negSucc 9), (114, Int.negSucc 27), (115, 48),
  (117, 28), (120, Int.negSucc 9), (121, 263), (122, Int.negSucc 27), (123, 48), (129, Int.negSucc 1151), (130, 1152), (132, 224),
  (135, 224), (137, Int.negSucc 175), (138, 176), (140, 224), (141, 160), (142, Int.negSucc 159), (143, 224), (144, Int.negSucc 251),
  (145, 304), (147, 80), (148, Int.negSucc 251), (149, 304), (150, 504), (151, Int.negSucc 503), (152, 252), (153, 304),
  (154, Int.negSucc 419), (155, 600), (156, 252), (157, 304), (158, Int.negSucc 787), (159, 152), (160, Int.negSucc 37), (161, Int.negSucc 77),
  (162, Int.negSucc 39), (164, 10), (165, Int.negSucc 9), (166, Int.negSucc 19), (168, Int.negSucc 72), (169, 169), (170, 204), (171, Int.negSucc 45)
]

def block1 : SparseRow.Row := [
  (172, Int.negSucc 129), (173, Int.negSucc 51), (175, 18), (176, Int.negSucc 31), (177, 68), (178, 70), (179, Int.negSucc 137), (180, Int.negSucc 111),
  (181, 228), (182, 86), (183, Int.negSucc 393), (184, 40), (185, Int.negSucc 39), (186, 566), (187, Int.negSucc 677), (188, 40),
  (189, Int.negSucc 39), (190, Int.negSucc 41), (191, Int.negSucc 69), (192, 344), (193, 84), (194, 138), (195, 2), (196, Int.negSucc 231),
  (197, 28), (198, Int.negSucc 25), (199, Int.negSucc 113), (200, 812), (201, 552), (202, 606), (203, Int.negSucc 465), (204, 524),
  (205, 264), (206, 318), (207, Int.negSucc 177), (208, 40), (209, Int.negSucc 153), (210, Int.negSucc 77), (211, Int.negSucc 57), (213, Int.negSucc 153),
  (214, Int.negSucc 37), (215, Int.negSucc 17), (216, 136), (218, Int.negSucc 135), (219, Int.negSucc 135), (220, Int.negSucc 141), (222, 142), (223, 142),
  (227, Int.negSucc 19), (231, 116), (233, Int.negSucc 95), (234, 112), (237, Int.negSucc 95), (238, 112), (239, Int.negSucc 455), (240, 152),
  (241, Int.negSucc 131), (242, 318), (243, 86), (244, Int.negSucc 39), (245, 244), (246, Int.negSucc 429), (247, 26), (248, 348),
  (249, 632), (250, Int.negSucc 817), (251, 414), (252, 244), (253, Int.negSucc 39), (254, 226), (255, 178), (260, Int.negSucc 121),
  (261, Int.negSucc 61), (262, Int.negSucc 7), (263, Int.negSucc 7), (265, Int.negSucc 34), (267, Int.negSucc 34), (268, Int.negSucc 121), (269, Int.negSucc 53), (270, Int.negSucc 7),
  (276, 80), (279, Int.negSucc 151), (280, Int.negSucc 555), (281, 556), (282, Int.negSucc 555), (284, Int.negSucc 39), (285, Int.negSucc 39), (286, 40),
  (287, 152), (289, 142), (291, Int.negSucc 105), (293, Int.negSucc 141), (295, 50), (297, Int.negSucc 141), (299, Int.negSucc 239), (301, Int.negSucc 141),
  (303, Int.negSucc 207), (305, 76), (308, Int.negSucc 9), (310, Int.negSucc 27), (311, 48), (313, 35), (316, 10), (317, 68),
  (318, 28), (319, Int.negSucc 47), (320, 64), (321, Int.negSucc 431), (322, Int.negSucc 495), (323, 864), (325, Int.negSucc 1695), (327, 1696),
  (328, Int.negSucc 63), (330, 496), (331, Int.negSucc 431), (333, 608), (335, Int.negSucc 607), (336, Int.negSucc 89), (337, Int.negSucc 349), (338, Int.negSucc 295),
  (339, 436), (340, 202), (341, 462), (342, 408), (343, Int.negSucc 547), (344, 74), (345, Int.negSucc 185), (346, Int.negSucc 131)
]

def block2 : SparseRow.Row := [
  (347, 272), (348, Int.negSucc 393), (349, Int.negSucc 133), (350, Int.negSucc 187), (351, 48), (352, Int.negSucc 262), (355, 235), (356, 28),
  (359, Int.negSucc 27), (363, Int.negSucc 27), (371, Int.negSucc 287), (373, Int.negSucc 95), (374, 112), (379, Int.negSucc 43), (381, Int.negSucc 95), (382, 112),
  (383, 40), (385, 12), (386, 298), (387, Int.negSucc 165), (389, Int.negSucc 11), (390, Int.negSucc 297), (391, 166), (392, Int.negSucc 79),
  (394, Int.negSucc 671), (395, Int.negSucc 591), (396, Int.negSucc 79), (398, Int.negSucc 495), (399, Int.negSucc 415), (401, Int.negSucc 151), (403, 56), (405, Int.negSucc 119),
  (407, Int.negSucc 55), (409, Int.negSucc 211), (410, 60), (411, Int.negSucc 35), (412, Int.negSucc 19), (413, Int.negSucc 363), (415, Int.negSucc 95), (417, 88),
  (418, Int.negSucc 327), (419, Int.negSucc 7), (420, 48), (421, Int.negSucc 135), (422, 336), (423, 96), (424, 508), (425, Int.negSucc 363),
  (427, 460), (428, 48), (429, 96), (430, Int.negSucc 107), (433, Int.negSucc 37), (434, 88), (435, 38), (436, 120),
  (437, Int.negSucc 37), (438, 88), (439, 38), (440, Int.negSucc 341), (441, Int.negSucc 37), (442, 88), (443, 38), (444, 66),
  (445, 38), (446, Int.negSucc 87), (447, Int.negSucc 37), (448, 48), (449, 114), (450, 142), (451, 106), (453, 48),
  (454, 48), (455, 48), (456, Int.negSucc 47), (457, Int.negSucc 264), (458, Int.negSucc 292), (459, Int.negSucc 256), (465, Int.negSucc 303), (466, 368),
  (467, Int.negSucc 223), (468, 544), (471, 544), (472, 1840), (473, Int.negSucc 303), (474, 368), (475, 1616), (476, 384),
  (479, 384), (480, Int.negSucc 263), (481, Int.negSucc 3), (482, Int.negSucc 57), (483, Int.negSucc 81), (484, 152), (485, Int.negSucc 107), (486, Int.negSucc 53),
  (487, 194), (488, Int.negSucc 235), (489, Int.negSucc 495), (490, Int.negSucc 441), (491, 582), (492, Int.negSucc 355), (493, Int.negSucc 95), (494, Int.negSucc 149),
  (495, 10), (497, 76), (499, 76), (500, Int.negSucc 121), (501, Int.negSucc 53), (502, Int.negSucc 7), (505, 35), (507, 35),
  (508, 122), (509, 122), (510, 8), (511, 68), (513, 96), (514, Int.negSucc 111), (519, 424), (521, Int.negSucc 95),
  (522, 112), (523, 108), (527, Int.negSucc 151), (529, Int.negSucc 347), (530, 136), (531, Int.negSucc 211), (533, 368), (534, Int.negSucc 525)
]

def block3 : SparseRow.Row := [
  (535, 478), (536, 272), (537, Int.negSucc 535), (538, Int.negSucc 135), (539, Int.negSucc 399), (540, 40), (541, Int.negSucc 187), (542, Int.negSucc 565),
  (543, Int.negSucc 77), (544, Int.negSucc 19), (547, 56), (548, Int.negSucc 19), (549, Int.negSucc 39), (551, Int.negSucc 39), (552, 40), (553, 282),
  (554, 282), (555, Int.negSucc 75), (556, 20), (557, Int.negSucc 15), (558, Int.negSucc 55), (561, 136), (562, Int.negSucc 243), (563, 12),
  (564, 136), (565, Int.negSucc 39), (567, 80), (568, 500), (569, Int.negSucc 363), (570, 108), (571, 120), (572, 96),
  (574, 40), (576, 136), (579, 35), (580, Int.negSucc 135), (582, 56), (583, Int.negSucc 34), (584, 136), (586, 234),
  (587, 35), (588, 136), (590, 90), (591, 35), (592, Int.negSucc 352), (593, 154), (594, 391), (595, 371),
  (596, 48), (598, Int.negSucc 47), (599, Int.negSucc 47), (600, 202), (601, Int.negSucc 153), (602, Int.negSucc 239), (603, Int.negSucc 219), (608, Int.negSucc 223),
  (611, Int.negSucc 223), (613, Int.negSucc 543), (614, 544), (616, Int.negSucc 223), (617, Int.negSucc 1839), (618, 1840), (619, Int.negSucc 223), (621, Int.negSucc 383),
  (622, 384), (624, 272), (626, Int.negSucc 257), (627, 70), (628, 272), (630, Int.negSucc 913), (631, 70), (632, Int.negSucc 271),
  (634, 678), (635, Int.negSucc 69), (636, Int.negSucc 271), (638, 1198), (639, Int.negSucc 69), (640, Int.negSucc 49), (642, 50), (644, Int.negSucc 9),
  (646, 10), (648, 232), (649, Int.negSucc 13), (650, Int.negSucc 285), (651, 56), (653, 14), (654, 54), (655, Int.negSucc 55),
  (656, 112), (659, 112), (660, 112), (661, 224), (662, Int.negSucc 223), (663, 112), (672, 379), (675, 111),
  (676, Int.negSucc 124), (678, 232), (679, Int.negSucc 34), (680, Int.negSucc 244), (682, 366), (683, Int.negSucc 110), (684, 153), (686, 510),
  (687, Int.negSucc 34), (688, 68), (689, Int.negSucc 224), (690, Int.negSucc 37), (691, 58), (692, 10), (697, Int.negSucc 117), (698, Int.negSucc 9),
  (699, Int.negSucc 9), (700, 38), (704, Int.negSucc 1087), (705, Int.negSucc 255), (707, Int.negSucc 1199), (708, 1728), (709, Int.negSucc 687), (710, 640),
  (711, 1696), (712, 720), (713, Int.negSucc 703), (714, 960), (715, 832), (716, 736), (717, 624), (718, Int.negSucc 511)
]

def block4 : SparseRow.Row := [
  (719, 544), (720, Int.negSucc 311), (721, Int.negSucc 595), (722, 782), (723, Int.negSucc 377), (724, 424), (725, 708), (726, Int.negSucc 893),
  (727, 490), (728, Int.negSucc 147), (729, Int.negSucc 431), (730, 618), (731, Int.negSucc 213), (732, Int.negSucc 171), (733, 112), (734, Int.negSucc 297),
  (735, Int.negSucc 105), (739, Int.negSucc 27), (740, 48), (743, Int.negSucc 47), (744, Int.negSucc 150), (747, 179), (753, 80), (754, Int.negSucc 79),
  (755, Int.negSucc 151), (756, 136), (757, Int.negSucc 135), (758, 136), (760, 460), (761, Int.negSucc 379), (762, 380), (763, Int.negSucc 151),
  (764, 96), (765, Int.negSucc 95), (766, 96), (768, 888), (769, 264), (770, 176), (771, 56), (772, 384),
  (773, 848), (774, 176), (775, 56), (776, Int.negSucc 619), (777, 36), (778, Int.negSucc 135), (779, Int.negSucc 95), (780, Int.negSucc 251),
  (781, 484), (782, Int.negSucc 135), (783, Int.negSucc 95), (785, Int.negSucc 61), (786, Int.negSucc 23), (787, 46), (789, Int.negSucc 13), (790, Int.negSucc 91),
  (791, 18), (793, 126), (794, 126), (796, 152), (798, Int.negSucc 151), (800, 192), (801, Int.negSucc 231), (802, 968),
  (803, Int.negSucc 895), (804, 464), (805, Int.negSucc 231), (806, 1144), (807, Int.negSucc 799), (808, 144), (809, Int.negSucc 39), (811, 296),
  (812, Int.negSucc 1151), (813, 40), (814, Int.negSucc 687), (815, Int.negSucc 391), (816, Int.negSucc 151), (817, 60), (818, Int.negSucc 429), (819, 114),
  (820, 504), (821, Int.negSucc 595), (822, Int.negSucc 1085), (823, Int.negSucc 541), (824, Int.negSucc 267), (825, 360), (826, 850), (827, 306),
  (828, Int.negSucc 787), (829, 880), (830, 1370), (831, 826), (836, Int.negSucc 53), (837, Int.negSucc 13), (839, 56), (840, Int.negSucc 34),
  (842, 35), (844, Int.negSucc 45), (845, Int.negSucc 13), (846, Int.negSucc 7), (847, 56), (852, 232), (853, Int.negSucc 39), (854, Int.negSucc 215),
  (855, 176), (856, Int.negSucc 555), (857, 556), (859, Int.negSucc 555), (860, Int.negSucc 191), (862, 216), (863, Int.negSucc 135), (866, 136),
  (867, 136), (868, 196), (869, Int.negSucc 175), (870, Int.negSucc 721), (871, Int.negSucc 65), (872, 40), (873, 540), (874, Int.negSucc 175),
  (875, 404), (876, Int.negSucc 315), (877, 420), (878, 842), (879, 310), (880, Int.negSucc 229), (881, 234), (882, 346)
]

def block5 : SparseRow.Row := [
  (883, 210), (884, Int.negSucc 513), (885, Int.negSucc 221), (886, 330), (887, Int.negSucc 97), (888, 28), (889, Int.negSucc 133), (890, Int.negSucc 63),
  (891, Int.negSucc 189), (892, Int.negSucc 457), (893, Int.negSucc 261), (894, 274), (895, Int.negSucc 137), (897, Int.negSucc 95), (898, Int.negSucc 283), (899, 340),
  (900, Int.negSucc 623), (901, 488), (903, Int.negSucc 391), (904, 556), (905, Int.negSucc 459), (906, 656), (907, Int.negSucc 155), (908, 624),
  (909, Int.negSucc 487), (910, 116), (911, 236), (912, Int.negSucc 487), (913, 420), (914, Int.negSucc 89), (915, Int.negSucc 473), (916, 168),
  (917, Int.negSucc 235), (918, 566), (919, 182), (920, 68), (922, Int.negSucc 329), (923, 54), (924, Int.negSucc 451), (925, 520),
  (926, Int.negSucc 849), (927, Int.negSucc 465), (928, Int.negSucc 75), (930, 76), (932, Int.negSucc 67), (933, 14), (934, 122), (935, Int.negSucc 55),
  (936, Int.negSucc 34), (938, 35), (941, Int.negSucc 13), (942, Int.negSucc 53), (943, 56), (944, Int.negSucc 39), (945, 56), (946, Int.negSucc 107),
  (947, Int.negSucc 39), (950, Int.negSucc 423), (952, 40), (953, Int.negSucc 55), (955, 40), (958, 152), (960, 272), (962, Int.negSucc 105),
  (963, 70), (964, Int.negSucc 271), (966, 218), (967, Int.negSucc 69), (968, Int.negSucc 271), (970, 606), (971, Int.negSucc 69), (972, 272),
  (974, Int.negSucc 13), (975, 70), (977, Int.negSucc 125), (979, Int.negSucc 125), (981, Int.negSucc 9), (983, Int.negSucc 9), (984, Int.negSucc 121), (985, 12),
  (986, Int.negSucc 7), (987, 66), (988, Int.negSucc 121), (989, Int.negSucc 53), (990, Int.negSucc 7), (993, Int.negSucc 231), (994, 232), (997, Int.negSucc 583),
  (998, 584), (1000, Int.negSucc 111), (1003, Int.negSucc 111), (1004, 112), (1005, 224), (1006, Int.negSucc 223), (1007, 112), (1009, Int.negSucc 247),
  (1010, Int.negSucc 301), (1011, 510), (1012, 424), (1013, 4), (1014, 520), (1015, Int.negSucc 19), (1016, Int.negSucc 187), (1017, 24),
  (1018, Int.negSucc 489), (1019, 238), (1020, Int.negSucc 131), (1021, 44), (1022, Int.negSucc 35), (1023, Int.negSucc 59), (1024, Int.negSucc 155), (1025, Int.negSucc 23),
  (1026, Int.negSucc 23), (1027, 120), (1028, Int.negSucc 75), (1029, 96), (1030, 56), (1031, 136), (1032, 52), (1033, 294),
  (1034, 294), (1035, Int.negSucc 87), (1036, 20), (1037, Int.negSucc 15), (1038, Int.negSucc 55), (1040, Int.negSucc 95), (1042, 92), (1043, 140)
]

def block6 : SparseRow.Row := [
  (1045, 40), (1047, 112), (1048, Int.negSucc 95), (1050, 240), (1051, Int.negSucc 251), (1052, 40), (1054, Int.negSucc 39), (1055, 112),
  (1057, Int.negSucc 141), (1059, Int.negSucc 89), (1061, 142), (1063, 146), (1065, Int.negSucc 141), (1067, 144), (1069, Int.negSucc 141), (1076, 74),
  (1077, Int.negSucc 153), (1078, Int.negSucc 111), (1079, Int.negSucc 91), (1080, 35), (1082, Int.negSucc 34), (1083, Int.negSucc 34), (1084, 66), (1085, Int.negSucc 153),
  (1086, Int.negSucc 103), (1087, Int.negSucc 83), (1092, 64), (1094, Int.negSucc 495), (1095, 432), (1097, Int.negSucc 2223), (1099, 2224), (1100, Int.negSucc 63),
  (1101, 160), (1102, 496), (1103, Int.negSucc 591), (1104, 16), (1105, 52), (1106, Int.negSucc 381), (1107, 2), (1108, 96),
  (1109, Int.negSucc 163), (1110, 494), (1111, 110), (1112, 484), (1113, Int.negSucc 415), (1114, 86), (1115, 470), (1116, 196),
  (1117, Int.negSucc 127), (1118, Int.negSucc 201), (1119, 182), (1120, 38), (1121, 154), (1123, Int.negSucc 19), (1124, Int.negSucc 173), (1125, Int.negSucc 153),
  (1126, 136), (1127, 156), (1128, Int.negSucc 135), (1130, 136), (1131, 136), (1132, Int.negSucc 141), (1134, 142), (1135, 142),
  (1136, 40), (1137, Int.negSucc 55), (1138, 112), (1139, 40), (1140, Int.negSucc 39), (1141, 56), (1143, Int.negSucc 39), (1146, Int.negSucc 447),
  (1150, Int.negSucc 95), (1153, Int.negSucc 271), (1154, Int.negSucc 19), (1155, 292), (1157, 272), (1158, 20), (1159, Int.negSucc 291), (1160, 428),
  (1161, 440), (1162, Int.negSucc 449), (1163, 318), (1164, 252), (1165, 264), (1166, Int.negSucc 449), (1167, 318), (1171, 56),
  (1173, 80), (1175, 56), (1176, Int.negSucc 261), (1177, 50), (1178, 322), (1179, 226), (1180, 116), (1181, 268),
  (1182, Int.negSucc 95), (1185, 48), (1186, Int.negSucc 35), (1187, Int.negSucc 67), (1188, Int.negSucc 47), (1190, Int.negSucc 11), (1191, 116), (1192, Int.negSucc 547),
  (1193, 460), (1194, Int.negSucc 471), (1195, 148), (1196, Int.negSucc 87), (1198, 28), (1200, 428), (1201, Int.negSucc 359), (1202, 30),
  (1203, 414), (1204, 668), (1205, Int.negSucc 599), (1206, 270), (1207, 654), (1208, Int.negSucc 255), (1209, 324), (1210, Int.negSucc 653),
  (1211, Int.negSucc 269), (1212, Int.negSucc 295), (1213, 228), (1214, 102), (1215, Int.negSucc 281), (1217, Int.negSucc 125), (1218, Int.negSucc 125), (1219, Int.negSucc 125)
]

def block7 : SparseRow.Row := [
  (1221, Int.negSucc 9), (1222, Int.negSucc 9), (1223, Int.negSucc 9), (1224, 48), (1225, 74), (1226, 102), (1227, 66), (1228, 48),
  (1229, 8), (1230, 36), (1234, 116), (1238, 292), (1240, Int.negSucc 39), (1241, 56), (1242, Int.negSucc 111), (1243, Int.negSucc 39),
  (1244, 40), (1245, Int.negSucc 55), (1247, 40), (1248, Int.negSucc 75), (1249, 440), (1250, 20), (1252, Int.negSucc 75), (1253, 872),
  (1254, 20), (1256, Int.negSucc 75), (1257, 60), (1258, 20), (1260, Int.negSucc 75), (1261, 356), (1262, 20), (1267, Int.negSucc 7),
  (1269, 40), (1270, 40), (1271, Int.negSucc 7), (1273, Int.negSucc 135), (1274, Int.negSucc 135), (1277, 142), (1278, 142), (1280, Int.negSucc 39),
  (1282, Int.negSucc 39), (1284, 232), (1286, 232), (1289, 152), (1290, Int.negSucc 215), (1291, 368), (1292, Int.negSucc 911), (1293, 152),
  (1294, Int.negSucc 1127), (1295, 368), (1296, 40), (1297, Int.negSucc 51), (1298, Int.negSucc 329), (1299, 134), (1300, 392), (1301, Int.negSucc 403),
  (1302, Int.negSucc 329), (1303, 134), (1304, Int.negSucc 295), (1305, 376), (1306, Int.negSucc 95), (1307, Int.negSucc 175), (1308, Int.negSucc 271), (1309, 192),
  (1311, 80), (1312, Int.negSucc 191), (1313, 40), (1314, 96), (1315, Int.negSucc 79), (1317, 40), (1318, Int.negSucc 95), (1319, 80),
  (1320, 72), (1321, 4), (1322, 60), (1323, 4), (1325, Int.negSucc 55), (1327, Int.negSucc 55), (1328, 56), (1329, 88),
  (1330, Int.negSucc 119), (1331, 8), (1332, 144), (1334, Int.negSucc 207), (1335, 96), (1336, 48), (1337, 40), (1338, Int.negSucc 355),
  (1339, 40), (1340, Int.negSucc 47), (1341, Int.negSucc 39), (1342, 316), (1344, 172), (1345, Int.negSucc 79), (1346, 410), (1347, Int.negSucc 133),
  (1348, Int.negSucc 59), (1349, Int.negSucc 31), (1350, Int.negSucc 521), (1351, 22), (1352, 520), (1353, Int.negSucc 611), (1354, Int.negSucc 1101), (1355, Int.negSucc 557),
  (1356, 456), (1357, Int.negSucc 547), (1358, Int.negSucc 1037), (1359, Int.negSucc 493), (1360, 10), (1362, 28), (1363, Int.negSucc 47), (1364, Int.negSucc 9),
  (1365, 136), (1366, Int.negSucc 27), (1367, 48), (1369, 136), (1373, 142), (1377, 192), (1378, Int.negSucc 215), (1379, Int.negSucc 55),
  (1380, Int.negSucc 111), (1381, Int.negSucc 79), (1382, 216), (1383, Int.negSucc 55), (1384, 448), (1385, Int.negSucc 447), (1387, 448), (1388, 96)
]

def block8 : SparseRow.Row := [
  (1389, Int.negSucc 95), (1391, 96), (1393, Int.negSucc 283), (1395, Int.negSucc 51), (1397, Int.negSucc 283), (1399, 380), (1401, Int.negSucc 283), (1403, Int.negSucc 431),
  (1405, Int.negSucc 283), (1407, Int.negSucc 135), (1409, 50), (1410, 50), (1413, 10), (1414, 10), (1417, Int.negSucc 231), (1418, Int.negSucc 231),
  (1419, 8), (1423, Int.negSucc 7), (1424, 32), (1425, Int.negSucc 223), (1426, Int.negSucc 247), (1427, 440), (1428, 32), (1430, Int.negSucc 247),
  (1431, 216), (1440, Int.negSucc 75), (1441, Int.negSucc 163), (1442, 20), (1444, 76), (1445, 276), (1446, Int.negSucc 19), (1448, Int.negSucc 75),
  (1450, 20), (1452, 76), (1453, Int.negSucc 319), (1454, Int.negSucc 19), (1456, Int.negSucc 87), (1459, 60), (1460, Int.negSucc 47), (1463, 76),
  (1464, Int.negSucc 135), (1467, 136), (1468, Int.negSucc 141), (1471, 142), (1473, Int.negSucc 151), (1474, 216), (1475, Int.negSucc 367), (1476, 224),
  (1477, 152), (1478, 8), (1479, 368), (1480, Int.negSucc 895), (1482, Int.negSucc 895), (1484, Int.negSucc 191), (1486, Int.negSucc 191), (1488, 512),
  (1489, Int.negSucc 247), (1490, 210), (1491, 510), (1492, Int.negSucc 119), (1493, 36), (1494, Int.negSucc 23), (1495, Int.negSucc 51), (1496, 28),
  (1497, 288), (1498, 330), (1499, Int.negSucc 549), (1500, 364), (1501, Int.negSucc 155), (1502, 268), (1503, 172), (1504, Int.negSucc 115),
  (1505, 272), (1506, 232), (1507, 248), (1508, Int.negSucc 319), (1509, 12), (1510, 136), (1511, 136), (1512, 122),
  (1513, Int.negSucc 15), (1514, Int.negSucc 85), (1515, 40), (1516, 320), (1517, 124), (1518, Int.negSucc 135), (1521, 40), (1522, Int.negSucc 159),
  (1523, 88), (1524, Int.negSucc 95), (1526, 212), (1527, 156), (1528, Int.negSucc 39), (1530, Int.negSucc 63), (1531, 244), (1532, 96),
  (1534, Int.negSucc 95), (1536, 728), (1537, 444), (1538, Int.negSucc 257), (1539, 662), (1540, Int.negSucc 615), (1541, Int.negSucc 331), (1542, 146),
  (1543, Int.negSucc 549), (1544, Int.negSucc 35), (1545, 248), (1546, Int.negSucc 433), (1547, 30), (1548, Int.negSucc 99), (1549, 184), (1550, Int.negSucc 369),
  (1551, Int.negSucc 33), (1552, Int.negSucc 9), (1553, Int.negSucc 39), (1554, Int.negSucc 27), (1555, 48), (1556, Int.negSucc 9), (1558, Int.negSucc 27), (1559, 48),
  (1561, Int.negSucc 135), (1565, 142), (1568, Int.negSucc 19), (1569, 20), (1570, Int.negSucc 19), (1572, 116), (1573, Int.negSucc 115), (1574, 116)
]

def block9 : SparseRow.Row := [
  (1577, 80), (1578, Int.negSucc 79), (1579, Int.negSucc 151), (1580, Int.negSucc 455), (1581, 536), (1582, Int.negSucc 535), (1583, Int.negSucc 151), (1584, Int.negSucc 251),
  (1585, 304), (1586, Int.negSucc 79), (1588, 252), (1589, Int.negSucc 303), (1590, 120), (1591, 40), (1592, 252), (1593, 304),
  (1594, Int.negSucc 419), (1595, Int.negSucc 23), (1596, Int.negSucc 251), (1597, Int.negSucc 303), (1598, Int.negSucc 323), (1599, 496), (1600, 78), (1601, Int.negSucc 37),
  (1603, Int.negSucc 115), (1604, 10), (1605, 10), (1609, Int.negSucc 72), (1610, Int.negSucc 37), (1611, Int.negSucc 82), (1612, Int.negSucc 83), (1613, Int.negSucc 134),
  (1614, 30), (1615, Int.negSucc 80), (1616, 40), (1617, Int.negSucc 271), (1618, 80), (1619, 40), (1620, Int.negSucc 39), (1621, Int.negSucc 543),
  (1622, 368), (1623, 328), (1624, Int.negSucc 31), (1625, Int.negSucc 183), (1626, 664), (1627, Int.negSucc 479), (1628, 112), (1629, 24),
  (1631, 56), (1633, Int.negSucc 271), (1634, 20), (1635, 252), (1637, Int.negSucc 271), (1638, 372), (1639, Int.negSucc 99), (1640, Int.negSucc 339),
  (1641, Int.negSucc 327), (1642, Int.negSucc 793), (1643, 662), (1644, 244), (1645, 232), (1646, 226), (1647, Int.negSucc 93), (1650, Int.negSucc 55),
  (1651, 120), (1653, 80), (1654, Int.negSucc 55), (1655, 120), (1656, Int.negSucc 373), (1657, Int.negSucc 305), (1658, Int.negSucc 361), (1659, Int.negSucc 305),
  (1660, 136), (1661, 80), (1662, 136), (1663, 80), (1665, Int.negSucc 87), (1666, 76), (1667, Int.negSucc 67), (1668, Int.negSucc 87),
  (1670, 28), (1671, Int.negSucc 195), (1672, 48), (1674, 12), (1676, Int.negSucc 47), (1678, Int.negSucc 11), (1680, Int.negSucc 119), (1681, 188),
  (1682, Int.negSucc 517), (1683, Int.negSucc 133), (1684, 312), (1685, Int.negSucc 243), (1686, Int.negSucc 85), (1687, 298), (1688, Int.negSucc 499), (1689, 568),
  (1690, Int.negSucc 897), (1691, Int.negSucc 513), (1692, Int.negSucc 203), (1693, 272), (1694, Int.negSucc 601), (1695, Int.negSucc 217), (1699, Int.negSucc 7), (1701, 28),
  (1702, 28), (1705, 263), (1706, 263), (1707, Int.negSucc 7), (1714, Int.negSucc 287), (1716, Int.negSucc 39), (1717, 56), (1719, Int.negSucc 39),
  (1722, Int.negSucc 43), (1724, Int.negSucc 39), (1725, 56), (1726, 40), (1727, Int.negSucc 39), (1728, Int.negSucc 37), (1729, 342), (1730, 10),
  (1732, Int.negSucc 37), (1733, 462), (1734, 10), (1736, Int.negSucc 37), (1738, 10), (1740, 38), (1741, Int.negSucc 275), (1742, Int.negSucc 9)
]

def block10 : SparseRow.Row := [
  (1748, 48), (1749, Int.negSucc 391), (1750, Int.negSucc 363), (1751, Int.negSucc 399), (1753, Int.negSucc 34), (1754, Int.negSucc 34), (1755, Int.negSucc 34), (1756, 48),
  (1757, Int.negSucc 383), (1758, Int.negSucc 355), (1759, Int.negSucc 391), (1764, 160), (1765, 304), (1766, Int.negSucc 271), (1767, 736), (1768, Int.negSucc 2223),
  (1770, Int.negSucc 2223), (1773, Int.negSucc 303), (1774, 432), (1775, Int.negSucc 735), (1777, 362), (1778, 48), (1779, 370), (1781, 766),
  (1782, Int.negSucc 27), (1783, Int.negSucc 313), (1786, 48), (1787, 584), (1789, Int.negSucc 559), (1790, 28), (1791, 440), (1793, Int.negSucc 37),
  (1794, Int.negSucc 37), (1795, Int.negSucc 37), (1796, Int.negSucc 17), (1797, Int.negSucc 143), (1798, Int.negSucc 19), (1799, 20), (1801, Int.negSucc 72), (1802, Int.negSucc 72),
  (1803, Int.negSucc 72), (1804, Int.negSucc 103), (1805, Int.negSucc 133), (1806, 56), (1808, Int.negSucc 2063), (1809, 2256), (1810, Int.negSucc 2223), (1811, Int.negSucc 2175),
  (1812, 2416), (1813, 1824), (1814, 2832), (1815, Int.negSucc 2479), (1816, 48), (1817, 2368), (1818, Int.negSucc 111), (1819, Int.negSucc 2287),
  (1820, Int.negSucc 1951), (1821, Int.negSucc 2287), (1822, Int.negSucc 2527), (1823, 3104), (1824, Int.negSucc 37), (1825, 78), (1826, 10), (1828, Int.negSucc 37),
  (1829, Int.negSucc 153), (1830, 10), (1832, 38), (1833, 36), (1834, Int.negSucc 9), (1836, Int.negSucc 37), (1837, 144), (1838, 10),
  (1840, Int.negSucc 75), (1845, 8), (1846, Int.negSucc 19), (1848, Int.negSucc 34), (1852, Int.negSucc 67), (1853, Int.negSucc 7), (1854, 20), (1857, Int.negSucc 303),
  (1858, 432), (1859, Int.negSucc 735), (1860, 1696), (1862, 1696), (1864, 432), (1865, 304), (1867, 736), (1868, Int.negSucc 607),
  (1870, Int.negSucc 607), (1872, Int.negSucc 583), (1873, 40), (1874, Int.negSucc 175), (1875, Int.negSucc 55), (1876, 624), (1878, 176), (1879, 56),
  (1880, 236), (1881, Int.negSucc 275), (1882, 136), (1883, 96), (1884, Int.negSucc 979), (1885, 748), (1886, Int.negSucc 135), (1887, Int.negSucc 95),
  (1888, Int.negSucc 101), (1890, 38), (1891, 112), (1892, Int.negSucc 121), (1894, 30), (1895, 92), (1896, Int.negSucc 125), (1899, 126),
  (1901, 152), (1903, 152), (1904, 152), (1905, 40), (1906, 264), (1907, Int.negSucc 263), (1908, Int.negSucc 311), (1909, 40),
  (1910, 24), (1911, Int.negSucc 263), (1912, Int.negSucc 1127), (1913, 232), (1914, Int.negSucc 855), (1915, Int.negSucc 151), (1916, 40), (1917, Int.negSucc 231)
]

def block11 : SparseRow.Row := [
  (1918, 352), (1919, Int.negSucc 431), (1921, Int.negSucc 91), (1922, Int.negSucc 581), (1923, Int.negSucc 37), (1924, Int.negSucc 431), (1925, 340), (1926, Int.negSucc 149),
  (1927, 394), (1928, 380), (1929, Int.negSucc 471), (1930, Int.negSucc 961), (1931, Int.negSucc 417), (1932, 84), (1933, Int.negSucc 175), (1934, Int.negSucc 665),
  (1935, Int.negSucc 121), (1937, Int.negSucc 3), (1938, Int.negSucc 3), (1939, Int.negSucc 7), (1941, 48), (1942, 48), (1945, Int.negSucc 146), (1946, Int.negSucc 146),
  (1947, 8), (1953, 192), (1954, Int.negSucc 215), (1955, Int.negSucc 55), (1956, 136), (1957, Int.negSucc 135), (1959, 136), (1960, 460),
  (1961, Int.negSucc 267), (1962, Int.negSucc 215), (1963, 404), (1964, 96), (1965, Int.negSucc 95), (1967, 96), (1969, Int.negSucc 283), (1971, 44),
  (1973, 284), (1975, 68), (1977, Int.negSucc 283), (1979, 208), (1981, 284), (1983, Int.negSucc 527), (1984, Int.negSucc 125), (1987, 126),
  (1988, Int.negSucc 9), (1991, 10), (1992, Int.negSucc 27), (1996, Int.negSucc 93), (1999, 66), (2001, 232), (2003, Int.negSucc 231), (2005, 584),
  (2007, Int.negSucc 583), (2008, 32), (2009, Int.negSucc 223), (2010, Int.negSucc 247), (2011, 440), (2012, Int.negSucc 31), (2014, 248), (2015, Int.negSucc 215),
  (2016, 309), (2017, Int.negSucc 37), (2018, 88), (2019, 38), (2020, 77), (2021, Int.negSucc 37), (2022, 88), (2023, 38),
  (2024, Int.negSucc 194), (2025, 38), (2026, Int.negSucc 87), (2027, Int.negSucc 37), (2028, 375), (2029, Int.negSucc 37), (2030, 88), (2031, 38),
  (2032, Int.negSucc 262), (2033, Int.negSucc 7), (2034, 20), (2036, 28), (2041, Int.negSucc 7), (2042, 20), (2048, Int.negSucc 1151), (2051, Int.negSucc 1151),
  (2053, Int.negSucc 303), (2054, 368), (2055, Int.negSucc 223), (2056, Int.negSucc 175), (2059, Int.negSucc 175), (2060, 160), (2061, Int.negSucc 303), (2062, 368),
  (2063, Int.negSucc 63), (2064, 124), (2066, Int.negSucc 294), (2067, 111), (2068, Int.negSucc 27), (2070, 527), (2071, Int.negSucc 34), (2072, Int.negSucc 237),
  (2074, Int.negSucc 80), (2075, 111), (2076, 234), (2078, Int.negSucc 400), (2079, 35), (2080, Int.negSucc 29), (2081, 76), (2083, Int.negSucc 39),
  (2085, Int.negSucc 9), (2086, Int.negSucc 9), (2087, Int.negSucc 9), (2088, Int.negSucc 77), (2089, 55), (2090, 219), (2091, 163), (2093, Int.negSucc 37),
  (2094, Int.negSucc 37), (2095, Int.negSucc 37), (2096, 496), (2097, Int.negSucc 223), (2098, 176), (2099, 464), (2100, 144), (2101, 208)
]

def block12 : SparseRow.Row := [
  (2102, Int.negSucc 463), (2103, 32), (2104, 2608), (2105, Int.negSucc 335), (2106, 448), (2107, 2416), (2108, 320), (2109, 256),
  (2111, 432), (2112, 480), (2113, 196), (2114, Int.negSucc 9), (2115, 414), (2116, 16), (2117, Int.negSucc 267), (2118, 454),
  (2119, Int.negSucc 49), (2120, Int.negSucc 251), (2121, 32), (2122, Int.negSucc 217), (2123, Int.negSucc 185), (2124, 612), (2125, 328), (2126, Int.negSucc 141),
  (2127, 546), (2128, 50), (2132, 10), (2137, 8), (2138, Int.negSucc 19), (2140, Int.negSucc 231), (2141, Int.negSucc 7), (2142, 20),
  (2144, 80), (2147, Int.negSucc 151), (2148, 192), (2149, Int.negSucc 111), (2150, 112), (2151, Int.negSucc 151), (2160, Int.negSucc 87), (2161, Int.negSucc 347),
  (2162, Int.negSucc 293), (2163, 434), (2164, 152), (2165, Int.negSucc 107), (2166, Int.negSucc 53), (2167, 194), (2168, Int.negSucc 771), (2169, Int.negSucc 1031),
  (2170, Int.negSucc 977), (2171, 1118), (2172, 220), (2173, 480), (2174, 426), (2175, Int.negSucc 565), (2177, Int.negSucc 49), (2178, Int.negSucc 49),
  (2179, Int.negSucc 49), (2181, Int.negSucc 9), (2182, Int.negSucc 9), (2183, Int.negSucc 9), (2184, 48), (2185, 240), (2186, 268), (2187, 232),
  (2188, Int.negSucc 47), (2189, Int.negSucc 7), (2190, Int.negSucc 35), (2193, Int.negSucc 95), (2194, 112), (2197, Int.negSucc 95), (2198, 112), (2199, 112),
  (2208, Int.negSucc 1091), (2209, 76), (2210, Int.negSucc 175), (2211, Int.negSucc 75), (2212, Int.negSucc 435), (2213, 76), (2214, Int.negSucc 175), (2215, Int.negSucc 75),
  (2216, 672), (2217, Int.negSucc 75), (2218, 176), (2219, 76), (2220, 152), (2221, Int.negSucc 75), (2222, 176), (2223, 76),
  (2224, Int.negSucc 39), (2225, Int.negSucc 13), (2226, Int.negSucc 13), (2227, 56), (2229, Int.negSucc 13), (2230, Int.negSucc 53), (2231, 56), (2232, Int.negSucc 135),
  (2234, 136), (2236, 142), (2238, Int.negSucc 141), (2240, Int.negSucc 39), (2243, Int.negSucc 39), (2244, 232), (2247, 232), (2249, Int.negSucc 151),
  (2250, 184), (2251, Int.negSucc 111), (2252, Int.negSucc 911), (2253, Int.negSucc 151), (2254, 184), (2255, Int.negSucc 1023), (2257, 52), (2258, Int.negSucc 47),
  (2259, 4), (2262, 28), (2263, Int.negSucc 59), (2265, Int.negSucc 185), (2266, 48), (2267, Int.negSucc 369), (2269, Int.negSucc 277), (2270, 28),
  (2271, Int.negSucc 337), (2272, Int.negSucc 37), (2278, Int.negSucc 37), (2279, 58), (2280, Int.negSucc 72), (2284, Int.negSucc 11), (2285, 144), (2286, 10)
]

def block13 : SparseRow.Row := [
  (2287, 10), (2288, Int.negSucc 943), (2289, 160), (2290, Int.negSucc 527), (2291, Int.negSucc 815), (2292, 1296), (2293, 592), (2294, 1136),
  (2295, Int.negSucc 511), (2296, 576), (2297, 800), (2299, 16), (2300, 304), (2301, Int.negSucc 719), (2302, 144), (2303, 800)
]

end Binding8

end Brent.Paper2.ActualJacobianKernel
