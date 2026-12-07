import Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitnessProduct

/-! Bounded kernel certificates for all 160 rows of the explicit left-inverse
product. Source binding is supplied by `CrossSecondLowerOriginalMinorCertificate`. -/

namespace Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
open CrossRuling
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem natural_row_1 : ∀ j : Fin 160,
    naturalProduct 1 j % 1021 = if (1 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_2 : ∀ j : Fin 160,
    naturalProduct 2 j % 1021 = if (2 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_3 : ∀ j : Fin 160,
    naturalProduct 3 j % 1021 = if (3 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_4 : ∀ j : Fin 160,
    naturalProduct 4 j % 1021 = if (4 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_5 : ∀ j : Fin 160,
    naturalProduct 5 j % 1021 = if (5 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_6 : ∀ j : Fin 160,
    naturalProduct 6 j % 1021 = if (6 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_7 : ∀ j : Fin 160,
    naturalProduct 7 j % 1021 = if (7 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_8 : ∀ j : Fin 160,
    naturalProduct 8 j % 1021 = if (8 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_9 : ∀ j : Fin 160,
    naturalProduct 9 j % 1021 = if (9 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_10 : ∀ j : Fin 160,
    naturalProduct 10 j % 1021 = if (10 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_11 : ∀ j : Fin 160,
    naturalProduct 11 j % 1021 = if (11 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_12 : ∀ j : Fin 160,
    naturalProduct 12 j % 1021 = if (12 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_13 : ∀ j : Fin 160,
    naturalProduct 13 j % 1021 = if (13 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_14 : ∀ j : Fin 160,
    naturalProduct 14 j % 1021 = if (14 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_15 : ∀ j : Fin 160,
    naturalProduct 15 j % 1021 = if (15 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_16 : ∀ j : Fin 160,
    naturalProduct 16 j % 1021 = if (16 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_17 : ∀ j : Fin 160,
    naturalProduct 17 j % 1021 = if (17 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_18 : ∀ j : Fin 160,
    naturalProduct 18 j % 1021 = if (18 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_19 : ∀ j : Fin 160,
    naturalProduct 19 j % 1021 = if (19 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_20 : ∀ j : Fin 160,
    naturalProduct 20 j % 1021 = if (20 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_21 : ∀ j : Fin 160,
    naturalProduct 21 j % 1021 = if (21 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_22 : ∀ j : Fin 160,
    naturalProduct 22 j % 1021 = if (22 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_23 : ∀ j : Fin 160,
    naturalProduct 23 j % 1021 = if (23 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_24 : ∀ j : Fin 160,
    naturalProduct 24 j % 1021 = if (24 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_25 : ∀ j : Fin 160,
    naturalProduct 25 j % 1021 = if (25 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_26 : ∀ j : Fin 160,
    naturalProduct 26 j % 1021 = if (26 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_27 : ∀ j : Fin 160,
    naturalProduct 27 j % 1021 = if (27 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_28 : ∀ j : Fin 160,
    naturalProduct 28 j % 1021 = if (28 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_29 : ∀ j : Fin 160,
    naturalProduct 29 j % 1021 = if (29 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_30 : ∀ j : Fin 160,
    naturalProduct 30 j % 1021 = if (30 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_31 : ∀ j : Fin 160,
    naturalProduct 31 j % 1021 = if (31 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_32 : ∀ j : Fin 160,
    naturalProduct 32 j % 1021 = if (32 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_33 : ∀ j : Fin 160,
    naturalProduct 33 j % 1021 = if (33 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_34 : ∀ j : Fin 160,
    naturalProduct 34 j % 1021 = if (34 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_35 : ∀ j : Fin 160,
    naturalProduct 35 j % 1021 = if (35 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_36 : ∀ j : Fin 160,
    naturalProduct 36 j % 1021 = if (36 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_37 : ∀ j : Fin 160,
    naturalProduct 37 j % 1021 = if (37 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_38 : ∀ j : Fin 160,
    naturalProduct 38 j % 1021 = if (38 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_39 : ∀ j : Fin 160,
    naturalProduct 39 j % 1021 = if (39 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_40 : ∀ j : Fin 160,
    naturalProduct 40 j % 1021 = if (40 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_41 : ∀ j : Fin 160,
    naturalProduct 41 j % 1021 = if (41 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_42 : ∀ j : Fin 160,
    naturalProduct 42 j % 1021 = if (42 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_43 : ∀ j : Fin 160,
    naturalProduct 43 j % 1021 = if (43 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_44 : ∀ j : Fin 160,
    naturalProduct 44 j % 1021 = if (44 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_45 : ∀ j : Fin 160,
    naturalProduct 45 j % 1021 = if (45 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_46 : ∀ j : Fin 160,
    naturalProduct 46 j % 1021 = if (46 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_47 : ∀ j : Fin 160,
    naturalProduct 47 j % 1021 = if (47 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_48 : ∀ j : Fin 160,
    naturalProduct 48 j % 1021 = if (48 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_49 : ∀ j : Fin 160,
    naturalProduct 49 j % 1021 = if (49 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_50 : ∀ j : Fin 160,
    naturalProduct 50 j % 1021 = if (50 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_51 : ∀ j : Fin 160,
    naturalProduct 51 j % 1021 = if (51 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_52 : ∀ j : Fin 160,
    naturalProduct 52 j % 1021 = if (52 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_53 : ∀ j : Fin 160,
    naturalProduct 53 j % 1021 = if (53 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_54 : ∀ j : Fin 160,
    naturalProduct 54 j % 1021 = if (54 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_55 : ∀ j : Fin 160,
    naturalProduct 55 j % 1021 = if (55 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_56 : ∀ j : Fin 160,
    naturalProduct 56 j % 1021 = if (56 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_57 : ∀ j : Fin 160,
    naturalProduct 57 j % 1021 = if (57 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_58 : ∀ j : Fin 160,
    naturalProduct 58 j % 1021 = if (58 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_59 : ∀ j : Fin 160,
    naturalProduct 59 j % 1021 = if (59 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_60 : ∀ j : Fin 160,
    naturalProduct 60 j % 1021 = if (60 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_61 : ∀ j : Fin 160,
    naturalProduct 61 j % 1021 = if (61 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_62 : ∀ j : Fin 160,
    naturalProduct 62 j % 1021 = if (62 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_63 : ∀ j : Fin 160,
    naturalProduct 63 j % 1021 = if (63 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_64 : ∀ j : Fin 160,
    naturalProduct 64 j % 1021 = if (64 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_65 : ∀ j : Fin 160,
    naturalProduct 65 j % 1021 = if (65 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_66 : ∀ j : Fin 160,
    naturalProduct 66 j % 1021 = if (66 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_67 : ∀ j : Fin 160,
    naturalProduct 67 j % 1021 = if (67 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_68 : ∀ j : Fin 160,
    naturalProduct 68 j % 1021 = if (68 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_69 : ∀ j : Fin 160,
    naturalProduct 69 j % 1021 = if (69 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_70 : ∀ j : Fin 160,
    naturalProduct 70 j % 1021 = if (70 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_71 : ∀ j : Fin 160,
    naturalProduct 71 j % 1021 = if (71 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_72 : ∀ j : Fin 160,
    naturalProduct 72 j % 1021 = if (72 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_73 : ∀ j : Fin 160,
    naturalProduct 73 j % 1021 = if (73 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_74 : ∀ j : Fin 160,
    naturalProduct 74 j % 1021 = if (74 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_75 : ∀ j : Fin 160,
    naturalProduct 75 j % 1021 = if (75 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_76 : ∀ j : Fin 160,
    naturalProduct 76 j % 1021 = if (76 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_77 : ∀ j : Fin 160,
    naturalProduct 77 j % 1021 = if (77 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_78 : ∀ j : Fin 160,
    naturalProduct 78 j % 1021 = if (78 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_79 : ∀ j : Fin 160,
    naturalProduct 79 j % 1021 = if (79 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_80 : ∀ j : Fin 160,
    naturalProduct 80 j % 1021 = if (80 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_81 : ∀ j : Fin 160,
    naturalProduct 81 j % 1021 = if (81 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_82 : ∀ j : Fin 160,
    naturalProduct 82 j % 1021 = if (82 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_83 : ∀ j : Fin 160,
    naturalProduct 83 j % 1021 = if (83 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_84 : ∀ j : Fin 160,
    naturalProduct 84 j % 1021 = if (84 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_85 : ∀ j : Fin 160,
    naturalProduct 85 j % 1021 = if (85 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_86 : ∀ j : Fin 160,
    naturalProduct 86 j % 1021 = if (86 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_87 : ∀ j : Fin 160,
    naturalProduct 87 j % 1021 = if (87 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_88 : ∀ j : Fin 160,
    naturalProduct 88 j % 1021 = if (88 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_89 : ∀ j : Fin 160,
    naturalProduct 89 j % 1021 = if (89 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_90 : ∀ j : Fin 160,
    naturalProduct 90 j % 1021 = if (90 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_91 : ∀ j : Fin 160,
    naturalProduct 91 j % 1021 = if (91 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_92 : ∀ j : Fin 160,
    naturalProduct 92 j % 1021 = if (92 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_93 : ∀ j : Fin 160,
    naturalProduct 93 j % 1021 = if (93 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_94 : ∀ j : Fin 160,
    naturalProduct 94 j % 1021 = if (94 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_95 : ∀ j : Fin 160,
    naturalProduct 95 j % 1021 = if (95 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_96 : ∀ j : Fin 160,
    naturalProduct 96 j % 1021 = if (96 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_97 : ∀ j : Fin 160,
    naturalProduct 97 j % 1021 = if (97 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_98 : ∀ j : Fin 160,
    naturalProduct 98 j % 1021 = if (98 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_99 : ∀ j : Fin 160,
    naturalProduct 99 j % 1021 = if (99 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_100 : ∀ j : Fin 160,
    naturalProduct 100 j % 1021 = if (100 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_101 : ∀ j : Fin 160,
    naturalProduct 101 j % 1021 = if (101 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_102 : ∀ j : Fin 160,
    naturalProduct 102 j % 1021 = if (102 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_103 : ∀ j : Fin 160,
    naturalProduct 103 j % 1021 = if (103 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_104 : ∀ j : Fin 160,
    naturalProduct 104 j % 1021 = if (104 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_105 : ∀ j : Fin 160,
    naturalProduct 105 j % 1021 = if (105 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_106 : ∀ j : Fin 160,
    naturalProduct 106 j % 1021 = if (106 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_107 : ∀ j : Fin 160,
    naturalProduct 107 j % 1021 = if (107 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_108 : ∀ j : Fin 160,
    naturalProduct 108 j % 1021 = if (108 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_109 : ∀ j : Fin 160,
    naturalProduct 109 j % 1021 = if (109 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_110 : ∀ j : Fin 160,
    naturalProduct 110 j % 1021 = if (110 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_111 : ∀ j : Fin 160,
    naturalProduct 111 j % 1021 = if (111 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_112 : ∀ j : Fin 160,
    naturalProduct 112 j % 1021 = if (112 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_113 : ∀ j : Fin 160,
    naturalProduct 113 j % 1021 = if (113 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_114 : ∀ j : Fin 160,
    naturalProduct 114 j % 1021 = if (114 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_115 : ∀ j : Fin 160,
    naturalProduct 115 j % 1021 = if (115 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_116 : ∀ j : Fin 160,
    naturalProduct 116 j % 1021 = if (116 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_117 : ∀ j : Fin 160,
    naturalProduct 117 j % 1021 = if (117 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_118 : ∀ j : Fin 160,
    naturalProduct 118 j % 1021 = if (118 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_119 : ∀ j : Fin 160,
    naturalProduct 119 j % 1021 = if (119 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_120 : ∀ j : Fin 160,
    naturalProduct 120 j % 1021 = if (120 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_121 : ∀ j : Fin 160,
    naturalProduct 121 j % 1021 = if (121 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_122 : ∀ j : Fin 160,
    naturalProduct 122 j % 1021 = if (122 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_123 : ∀ j : Fin 160,
    naturalProduct 123 j % 1021 = if (123 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_124 : ∀ j : Fin 160,
    naturalProduct 124 j % 1021 = if (124 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_125 : ∀ j : Fin 160,
    naturalProduct 125 j % 1021 = if (125 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_126 : ∀ j : Fin 160,
    naturalProduct 126 j % 1021 = if (126 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_127 : ∀ j : Fin 160,
    naturalProduct 127 j % 1021 = if (127 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_128 : ∀ j : Fin 160,
    naturalProduct 128 j % 1021 = if (128 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_129 : ∀ j : Fin 160,
    naturalProduct 129 j % 1021 = if (129 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_130 : ∀ j : Fin 160,
    naturalProduct 130 j % 1021 = if (130 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_131 : ∀ j : Fin 160,
    naturalProduct 131 j % 1021 = if (131 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_132 : ∀ j : Fin 160,
    naturalProduct 132 j % 1021 = if (132 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_133 : ∀ j : Fin 160,
    naturalProduct 133 j % 1021 = if (133 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_134 : ∀ j : Fin 160,
    naturalProduct 134 j % 1021 = if (134 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_135 : ∀ j : Fin 160,
    naturalProduct 135 j % 1021 = if (135 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_136 : ∀ j : Fin 160,
    naturalProduct 136 j % 1021 = if (136 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_137 : ∀ j : Fin 160,
    naturalProduct 137 j % 1021 = if (137 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_138 : ∀ j : Fin 160,
    naturalProduct 138 j % 1021 = if (138 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_139 : ∀ j : Fin 160,
    naturalProduct 139 j % 1021 = if (139 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_140 : ∀ j : Fin 160,
    naturalProduct 140 j % 1021 = if (140 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_141 : ∀ j : Fin 160,
    naturalProduct 141 j % 1021 = if (141 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_142 : ∀ j : Fin 160,
    naturalProduct 142 j % 1021 = if (142 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_143 : ∀ j : Fin 160,
    naturalProduct 143 j % 1021 = if (143 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_144 : ∀ j : Fin 160,
    naturalProduct 144 j % 1021 = if (144 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_145 : ∀ j : Fin 160,
    naturalProduct 145 j % 1021 = if (145 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_146 : ∀ j : Fin 160,
    naturalProduct 146 j % 1021 = if (146 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_147 : ∀ j : Fin 160,
    naturalProduct 147 j % 1021 = if (147 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_148 : ∀ j : Fin 160,
    naturalProduct 148 j % 1021 = if (148 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_149 : ∀ j : Fin 160,
    naturalProduct 149 j % 1021 = if (149 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_150 : ∀ j : Fin 160,
    naturalProduct 150 j % 1021 = if (150 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_151 : ∀ j : Fin 160,
    naturalProduct 151 j % 1021 = if (151 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_152 : ∀ j : Fin 160,
    naturalProduct 152 j % 1021 = if (152 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_153 : ∀ j : Fin 160,
    naturalProduct 153 j % 1021 = if (153 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_154 : ∀ j : Fin 160,
    naturalProduct 154 j % 1021 = if (154 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_155 : ∀ j : Fin 160,
    naturalProduct 155 j % 1021 = if (155 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_156 : ∀ j : Fin 160,
    naturalProduct 156 j % 1021 = if (156 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_157 : ∀ j : Fin 160,
    naturalProduct 157 j % 1021 = if (157 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_158 : ∀ j : Fin 160,
    naturalProduct 158 j % 1021 = if (158 : Fin 160) = j then 1 else 0 := by
  decide +kernel

private theorem natural_row_159 : ∀ j : Fin 160,
    naturalProduct 159 j % 1021 = if (159 : Fin 160) = j then 1 else 0 := by
  decide +kernel

theorem natural_product_rows : ∀ i j : Fin 160,
    naturalProduct i j % 1021 = if i = j then 1 else 0 := by
  intro i
  fin_cases i
  · exact natural_row_zero
  · exact natural_row_1
  · exact natural_row_2
  · exact natural_row_3
  · exact natural_row_4
  · exact natural_row_5
  · exact natural_row_6
  · exact natural_row_7
  · exact natural_row_8
  · exact natural_row_9
  · exact natural_row_10
  · exact natural_row_11
  · exact natural_row_12
  · exact natural_row_13
  · exact natural_row_14
  · exact natural_row_15
  · exact natural_row_16
  · exact natural_row_17
  · exact natural_row_18
  · exact natural_row_19
  · exact natural_row_20
  · exact natural_row_21
  · exact natural_row_22
  · exact natural_row_23
  · exact natural_row_24
  · exact natural_row_25
  · exact natural_row_26
  · exact natural_row_27
  · exact natural_row_28
  · exact natural_row_29
  · exact natural_row_30
  · exact natural_row_31
  · exact natural_row_32
  · exact natural_row_33
  · exact natural_row_34
  · exact natural_row_35
  · exact natural_row_36
  · exact natural_row_37
  · exact natural_row_38
  · exact natural_row_39
  · exact natural_row_40
  · exact natural_row_41
  · exact natural_row_42
  · exact natural_row_43
  · exact natural_row_44
  · exact natural_row_45
  · exact natural_row_46
  · exact natural_row_47
  · exact natural_row_48
  · exact natural_row_49
  · exact natural_row_50
  · exact natural_row_51
  · exact natural_row_52
  · exact natural_row_53
  · exact natural_row_54
  · exact natural_row_55
  · exact natural_row_56
  · exact natural_row_57
  · exact natural_row_58
  · exact natural_row_59
  · exact natural_row_60
  · exact natural_row_61
  · exact natural_row_62
  · exact natural_row_63
  · exact natural_row_64
  · exact natural_row_65
  · exact natural_row_66
  · exact natural_row_67
  · exact natural_row_68
  · exact natural_row_69
  · exact natural_row_70
  · exact natural_row_71
  · exact natural_row_72
  · exact natural_row_73
  · exact natural_row_74
  · exact natural_row_75
  · exact natural_row_76
  · exact natural_row_77
  · exact natural_row_78
  · exact natural_row_79
  · exact natural_row_80
  · exact natural_row_81
  · exact natural_row_82
  · exact natural_row_83
  · exact natural_row_84
  · exact natural_row_85
  · exact natural_row_86
  · exact natural_row_87
  · exact natural_row_88
  · exact natural_row_89
  · exact natural_row_90
  · exact natural_row_91
  · exact natural_row_92
  · exact natural_row_93
  · exact natural_row_94
  · exact natural_row_95
  · exact natural_row_96
  · exact natural_row_97
  · exact natural_row_98
  · exact natural_row_99
  · exact natural_row_100
  · exact natural_row_101
  · exact natural_row_102
  · exact natural_row_103
  · exact natural_row_104
  · exact natural_row_105
  · exact natural_row_106
  · exact natural_row_107
  · exact natural_row_108
  · exact natural_row_109
  · exact natural_row_110
  · exact natural_row_111
  · exact natural_row_112
  · exact natural_row_113
  · exact natural_row_114
  · exact natural_row_115
  · exact natural_row_116
  · exact natural_row_117
  · exact natural_row_118
  · exact natural_row_119
  · exact natural_row_120
  · exact natural_row_121
  · exact natural_row_122
  · exact natural_row_123
  · exact natural_row_124
  · exact natural_row_125
  · exact natural_row_126
  · exact natural_row_127
  · exact natural_row_128
  · exact natural_row_129
  · exact natural_row_130
  · exact natural_row_131
  · exact natural_row_132
  · exact natural_row_133
  · exact natural_row_134
  · exact natural_row_135
  · exact natural_row_136
  · exact natural_row_137
  · exact natural_row_138
  · exact natural_row_139
  · exact natural_row_140
  · exact natural_row_141
  · exact natural_row_142
  · exact natural_row_143
  · exact natural_row_144
  · exact natural_row_145
  · exact natural_row_146
  · exact natural_row_147
  · exact natural_row_148
  · exact natural_row_149
  · exact natural_row_150
  · exact natural_row_151
  · exact natural_row_152
  · exact natural_row_153
  · exact natural_row_154
  · exact natural_row_155
  · exact natural_row_156
  · exact natural_row_157
  · exact natural_row_158
  · exact natural_row_159

theorem witness_product : leftInverseWitness * minorTable = (1 : M 160) := by
  apply Matrix.ext
  intro i j
  exact row_of_natural_residue i (natural_product_rows i) j

end Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness

