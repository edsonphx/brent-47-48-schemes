import Brent.Paper2.Nonlinear.CrossSecondLowerMinorNormalization
import Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitnessCertificate

/-! An exact left-inverse certificate for the original selected cross minor.
The original Gaussian inverse generator has a separate proof obligation. -/

namespace Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
open CrossRuling
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem normalized_row_0 : ∀ j : Fin 160,
    normalizedMinor 0 j = minorTable 0 j := by decide +kernel

private theorem normalized_row_1 : ∀ j : Fin 160,
    normalizedMinor 1 j = minorTable 1 j := by decide +kernel

private theorem normalized_row_2 : ∀ j : Fin 160,
    normalizedMinor 2 j = minorTable 2 j := by decide +kernel

private theorem normalized_row_3 : ∀ j : Fin 160,
    normalizedMinor 3 j = minorTable 3 j := by decide +kernel

private theorem normalized_row_4 : ∀ j : Fin 160,
    normalizedMinor 4 j = minorTable 4 j := by decide +kernel

private theorem normalized_row_5 : ∀ j : Fin 160,
    normalizedMinor 5 j = minorTable 5 j := by decide +kernel

private theorem normalized_row_6 : ∀ j : Fin 160,
    normalizedMinor 6 j = minorTable 6 j := by decide +kernel

private theorem normalized_row_7 : ∀ j : Fin 160,
    normalizedMinor 7 j = minorTable 7 j := by decide +kernel

private theorem normalized_row_8 : ∀ j : Fin 160,
    normalizedMinor 8 j = minorTable 8 j := by decide +kernel

private theorem normalized_row_9 : ∀ j : Fin 160,
    normalizedMinor 9 j = minorTable 9 j := by decide +kernel

private theorem normalized_row_10 : ∀ j : Fin 160,
    normalizedMinor 10 j = minorTable 10 j := by decide +kernel

private theorem normalized_row_11 : ∀ j : Fin 160,
    normalizedMinor 11 j = minorTable 11 j := by decide +kernel

private theorem normalized_row_12 : ∀ j : Fin 160,
    normalizedMinor 12 j = minorTable 12 j := by decide +kernel

private theorem normalized_row_13 : ∀ j : Fin 160,
    normalizedMinor 13 j = minorTable 13 j := by decide +kernel

private theorem normalized_row_14 : ∀ j : Fin 160,
    normalizedMinor 14 j = minorTable 14 j := by decide +kernel

private theorem normalized_row_15 : ∀ j : Fin 160,
    normalizedMinor 15 j = minorTable 15 j := by decide +kernel

private theorem normalized_row_16 : ∀ j : Fin 160,
    normalizedMinor 16 j = minorTable 16 j := by decide +kernel

private theorem normalized_row_17 : ∀ j : Fin 160,
    normalizedMinor 17 j = minorTable 17 j := by decide +kernel

private theorem normalized_row_18 : ∀ j : Fin 160,
    normalizedMinor 18 j = minorTable 18 j := by decide +kernel

private theorem normalized_row_19 : ∀ j : Fin 160,
    normalizedMinor 19 j = minorTable 19 j := by decide +kernel

private theorem normalized_row_20 : ∀ j : Fin 160,
    normalizedMinor 20 j = minorTable 20 j := by decide +kernel

private theorem normalized_row_21 : ∀ j : Fin 160,
    normalizedMinor 21 j = minorTable 21 j := by decide +kernel

private theorem normalized_row_22 : ∀ j : Fin 160,
    normalizedMinor 22 j = minorTable 22 j := by decide +kernel

private theorem normalized_row_23 : ∀ j : Fin 160,
    normalizedMinor 23 j = minorTable 23 j := by decide +kernel

private theorem normalized_row_24 : ∀ j : Fin 160,
    normalizedMinor 24 j = minorTable 24 j := by decide +kernel

private theorem normalized_row_25 : ∀ j : Fin 160,
    normalizedMinor 25 j = minorTable 25 j := by decide +kernel

private theorem normalized_row_26 : ∀ j : Fin 160,
    normalizedMinor 26 j = minorTable 26 j := by decide +kernel

private theorem normalized_row_27 : ∀ j : Fin 160,
    normalizedMinor 27 j = minorTable 27 j := by decide +kernel

private theorem normalized_row_28 : ∀ j : Fin 160,
    normalizedMinor 28 j = minorTable 28 j := by decide +kernel

private theorem normalized_row_29 : ∀ j : Fin 160,
    normalizedMinor 29 j = minorTable 29 j := by decide +kernel

private theorem normalized_row_30 : ∀ j : Fin 160,
    normalizedMinor 30 j = minorTable 30 j := by decide +kernel

private theorem normalized_row_31 : ∀ j : Fin 160,
    normalizedMinor 31 j = minorTable 31 j := by decide +kernel

private theorem normalized_row_32 : ∀ j : Fin 160,
    normalizedMinor 32 j = minorTable 32 j := by decide +kernel

private theorem normalized_row_33 : ∀ j : Fin 160,
    normalizedMinor 33 j = minorTable 33 j := by decide +kernel

private theorem normalized_row_34 : ∀ j : Fin 160,
    normalizedMinor 34 j = minorTable 34 j := by decide +kernel

private theorem normalized_row_35 : ∀ j : Fin 160,
    normalizedMinor 35 j = minorTable 35 j := by decide +kernel

private theorem normalized_row_36 : ∀ j : Fin 160,
    normalizedMinor 36 j = minorTable 36 j := by decide +kernel

private theorem normalized_row_37 : ∀ j : Fin 160,
    normalizedMinor 37 j = minorTable 37 j := by decide +kernel

private theorem normalized_row_38 : ∀ j : Fin 160,
    normalizedMinor 38 j = minorTable 38 j := by decide +kernel

private theorem normalized_row_39 : ∀ j : Fin 160,
    normalizedMinor 39 j = minorTable 39 j := by decide +kernel

private theorem normalized_row_40 : ∀ j : Fin 160,
    normalizedMinor 40 j = minorTable 40 j := by decide +kernel

private theorem normalized_row_41 : ∀ j : Fin 160,
    normalizedMinor 41 j = minorTable 41 j := by decide +kernel

private theorem normalized_row_42 : ∀ j : Fin 160,
    normalizedMinor 42 j = minorTable 42 j := by decide +kernel

private theorem normalized_row_43 : ∀ j : Fin 160,
    normalizedMinor 43 j = minorTable 43 j := by decide +kernel

private theorem normalized_row_44 : ∀ j : Fin 160,
    normalizedMinor 44 j = minorTable 44 j := by decide +kernel

private theorem normalized_row_45 : ∀ j : Fin 160,
    normalizedMinor 45 j = minorTable 45 j := by decide +kernel

private theorem normalized_row_46 : ∀ j : Fin 160,
    normalizedMinor 46 j = minorTable 46 j := by decide +kernel

private theorem normalized_row_47 : ∀ j : Fin 160,
    normalizedMinor 47 j = minorTable 47 j := by decide +kernel

private theorem normalized_row_48 : ∀ j : Fin 160,
    normalizedMinor 48 j = minorTable 48 j := by decide +kernel

private theorem normalized_row_49 : ∀ j : Fin 160,
    normalizedMinor 49 j = minorTable 49 j := by decide +kernel

private theorem normalized_row_50 : ∀ j : Fin 160,
    normalizedMinor 50 j = minorTable 50 j := by decide +kernel

private theorem normalized_row_51 : ∀ j : Fin 160,
    normalizedMinor 51 j = minorTable 51 j := by decide +kernel

private theorem normalized_row_52 : ∀ j : Fin 160,
    normalizedMinor 52 j = minorTable 52 j := by decide +kernel

private theorem normalized_row_53 : ∀ j : Fin 160,
    normalizedMinor 53 j = minorTable 53 j := by decide +kernel

private theorem normalized_row_54 : ∀ j : Fin 160,
    normalizedMinor 54 j = minorTable 54 j := by decide +kernel

private theorem normalized_row_55 : ∀ j : Fin 160,
    normalizedMinor 55 j = minorTable 55 j := by decide +kernel

private theorem normalized_row_56 : ∀ j : Fin 160,
    normalizedMinor 56 j = minorTable 56 j := by decide +kernel

private theorem normalized_row_57 : ∀ j : Fin 160,
    normalizedMinor 57 j = minorTable 57 j := by decide +kernel

private theorem normalized_row_58 : ∀ j : Fin 160,
    normalizedMinor 58 j = minorTable 58 j := by decide +kernel

private theorem normalized_row_59 : ∀ j : Fin 160,
    normalizedMinor 59 j = minorTable 59 j := by decide +kernel

private theorem normalized_row_60 : ∀ j : Fin 160,
    normalizedMinor 60 j = minorTable 60 j := by decide +kernel

private theorem normalized_row_61 : ∀ j : Fin 160,
    normalizedMinor 61 j = minorTable 61 j := by decide +kernel

private theorem normalized_row_62 : ∀ j : Fin 160,
    normalizedMinor 62 j = minorTable 62 j := by decide +kernel

private theorem normalized_row_63 : ∀ j : Fin 160,
    normalizedMinor 63 j = minorTable 63 j := by decide +kernel

private theorem normalized_row_64 : ∀ j : Fin 160,
    normalizedMinor 64 j = minorTable 64 j := by decide +kernel

private theorem normalized_row_65 : ∀ j : Fin 160,
    normalizedMinor 65 j = minorTable 65 j := by decide +kernel

private theorem normalized_row_66 : ∀ j : Fin 160,
    normalizedMinor 66 j = minorTable 66 j := by decide +kernel

private theorem normalized_row_67 : ∀ j : Fin 160,
    normalizedMinor 67 j = minorTable 67 j := by decide +kernel

private theorem normalized_row_68 : ∀ j : Fin 160,
    normalizedMinor 68 j = minorTable 68 j := by decide +kernel

private theorem normalized_row_69 : ∀ j : Fin 160,
    normalizedMinor 69 j = minorTable 69 j := by decide +kernel

private theorem normalized_row_70 : ∀ j : Fin 160,
    normalizedMinor 70 j = minorTable 70 j := by decide +kernel

private theorem normalized_row_71 : ∀ j : Fin 160,
    normalizedMinor 71 j = minorTable 71 j := by decide +kernel

private theorem normalized_row_72 : ∀ j : Fin 160,
    normalizedMinor 72 j = minorTable 72 j := by decide +kernel

private theorem normalized_row_73 : ∀ j : Fin 160,
    normalizedMinor 73 j = minorTable 73 j := by decide +kernel

private theorem normalized_row_74 : ∀ j : Fin 160,
    normalizedMinor 74 j = minorTable 74 j := by decide +kernel

private theorem normalized_row_75 : ∀ j : Fin 160,
    normalizedMinor 75 j = minorTable 75 j := by decide +kernel

private theorem normalized_row_76 : ∀ j : Fin 160,
    normalizedMinor 76 j = minorTable 76 j := by decide +kernel

private theorem normalized_row_77 : ∀ j : Fin 160,
    normalizedMinor 77 j = minorTable 77 j := by decide +kernel

private theorem normalized_row_78 : ∀ j : Fin 160,
    normalizedMinor 78 j = minorTable 78 j := by decide +kernel

private theorem normalized_row_79 : ∀ j : Fin 160,
    normalizedMinor 79 j = minorTable 79 j := by decide +kernel

private theorem normalized_row_80 : ∀ j : Fin 160,
    normalizedMinor 80 j = minorTable 80 j := by decide +kernel

private theorem normalized_row_81 : ∀ j : Fin 160,
    normalizedMinor 81 j = minorTable 81 j := by decide +kernel

private theorem normalized_row_82 : ∀ j : Fin 160,
    normalizedMinor 82 j = minorTable 82 j := by decide +kernel

private theorem normalized_row_83 : ∀ j : Fin 160,
    normalizedMinor 83 j = minorTable 83 j := by decide +kernel

private theorem normalized_row_84 : ∀ j : Fin 160,
    normalizedMinor 84 j = minorTable 84 j := by decide +kernel

private theorem normalized_row_85 : ∀ j : Fin 160,
    normalizedMinor 85 j = minorTable 85 j := by decide +kernel

private theorem normalized_row_86 : ∀ j : Fin 160,
    normalizedMinor 86 j = minorTable 86 j := by decide +kernel

private theorem normalized_row_87 : ∀ j : Fin 160,
    normalizedMinor 87 j = minorTable 87 j := by decide +kernel

private theorem normalized_row_88 : ∀ j : Fin 160,
    normalizedMinor 88 j = minorTable 88 j := by decide +kernel

private theorem normalized_row_89 : ∀ j : Fin 160,
    normalizedMinor 89 j = minorTable 89 j := by decide +kernel

private theorem normalized_row_90 : ∀ j : Fin 160,
    normalizedMinor 90 j = minorTable 90 j := by decide +kernel

private theorem normalized_row_91 : ∀ j : Fin 160,
    normalizedMinor 91 j = minorTable 91 j := by decide +kernel

private theorem normalized_row_92 : ∀ j : Fin 160,
    normalizedMinor 92 j = minorTable 92 j := by decide +kernel

private theorem normalized_row_93 : ∀ j : Fin 160,
    normalizedMinor 93 j = minorTable 93 j := by decide +kernel

private theorem normalized_row_94 : ∀ j : Fin 160,
    normalizedMinor 94 j = minorTable 94 j := by decide +kernel

private theorem normalized_row_95 : ∀ j : Fin 160,
    normalizedMinor 95 j = minorTable 95 j := by decide +kernel

private theorem normalized_row_96 : ∀ j : Fin 160,
    normalizedMinor 96 j = minorTable 96 j := by decide +kernel

private theorem normalized_row_97 : ∀ j : Fin 160,
    normalizedMinor 97 j = minorTable 97 j := by decide +kernel

private theorem normalized_row_98 : ∀ j : Fin 160,
    normalizedMinor 98 j = minorTable 98 j := by decide +kernel

private theorem normalized_row_99 : ∀ j : Fin 160,
    normalizedMinor 99 j = minorTable 99 j := by decide +kernel

private theorem normalized_row_100 : ∀ j : Fin 160,
    normalizedMinor 100 j = minorTable 100 j := by decide +kernel

private theorem normalized_row_101 : ∀ j : Fin 160,
    normalizedMinor 101 j = minorTable 101 j := by decide +kernel

private theorem normalized_row_102 : ∀ j : Fin 160,
    normalizedMinor 102 j = minorTable 102 j := by decide +kernel

private theorem normalized_row_103 : ∀ j : Fin 160,
    normalizedMinor 103 j = minorTable 103 j := by decide +kernel

private theorem normalized_row_104 : ∀ j : Fin 160,
    normalizedMinor 104 j = minorTable 104 j := by decide +kernel

private theorem normalized_row_105 : ∀ j : Fin 160,
    normalizedMinor 105 j = minorTable 105 j := by decide +kernel

private theorem normalized_row_106 : ∀ j : Fin 160,
    normalizedMinor 106 j = minorTable 106 j := by decide +kernel

private theorem normalized_row_107 : ∀ j : Fin 160,
    normalizedMinor 107 j = minorTable 107 j := by decide +kernel

private theorem normalized_row_108 : ∀ j : Fin 160,
    normalizedMinor 108 j = minorTable 108 j := by decide +kernel

private theorem normalized_row_109 : ∀ j : Fin 160,
    normalizedMinor 109 j = minorTable 109 j := by decide +kernel

private theorem normalized_row_110 : ∀ j : Fin 160,
    normalizedMinor 110 j = minorTable 110 j := by decide +kernel

private theorem normalized_row_111 : ∀ j : Fin 160,
    normalizedMinor 111 j = minorTable 111 j := by decide +kernel

private theorem normalized_row_112 : ∀ j : Fin 160,
    normalizedMinor 112 j = minorTable 112 j := by decide +kernel

private theorem normalized_row_113 : ∀ j : Fin 160,
    normalizedMinor 113 j = minorTable 113 j := by decide +kernel

private theorem normalized_row_114 : ∀ j : Fin 160,
    normalizedMinor 114 j = minorTable 114 j := by decide +kernel

private theorem normalized_row_115 : ∀ j : Fin 160,
    normalizedMinor 115 j = minorTable 115 j := by decide +kernel

private theorem normalized_row_116 : ∀ j : Fin 160,
    normalizedMinor 116 j = minorTable 116 j := by decide +kernel

private theorem normalized_row_117 : ∀ j : Fin 160,
    normalizedMinor 117 j = minorTable 117 j := by decide +kernel

private theorem normalized_row_118 : ∀ j : Fin 160,
    normalizedMinor 118 j = minorTable 118 j := by decide +kernel

private theorem normalized_row_119 : ∀ j : Fin 160,
    normalizedMinor 119 j = minorTable 119 j := by decide +kernel

private theorem normalized_row_120 : ∀ j : Fin 160,
    normalizedMinor 120 j = minorTable 120 j := by decide +kernel

private theorem normalized_row_121 : ∀ j : Fin 160,
    normalizedMinor 121 j = minorTable 121 j := by decide +kernel

private theorem normalized_row_122 : ∀ j : Fin 160,
    normalizedMinor 122 j = minorTable 122 j := by decide +kernel

private theorem normalized_row_123 : ∀ j : Fin 160,
    normalizedMinor 123 j = minorTable 123 j := by decide +kernel

private theorem normalized_row_124 : ∀ j : Fin 160,
    normalizedMinor 124 j = minorTable 124 j := by decide +kernel

private theorem normalized_row_125 : ∀ j : Fin 160,
    normalizedMinor 125 j = minorTable 125 j := by decide +kernel

private theorem normalized_row_126 : ∀ j : Fin 160,
    normalizedMinor 126 j = minorTable 126 j := by decide +kernel

private theorem normalized_row_127 : ∀ j : Fin 160,
    normalizedMinor 127 j = minorTable 127 j := by decide +kernel

private theorem normalized_row_128 : ∀ j : Fin 160,
    normalizedMinor 128 j = minorTable 128 j := by decide +kernel

private theorem normalized_row_129 : ∀ j : Fin 160,
    normalizedMinor 129 j = minorTable 129 j := by decide +kernel

private theorem normalized_row_130 : ∀ j : Fin 160,
    normalizedMinor 130 j = minorTable 130 j := by decide +kernel

private theorem normalized_row_131 : ∀ j : Fin 160,
    normalizedMinor 131 j = minorTable 131 j := by decide +kernel

private theorem normalized_row_132 : ∀ j : Fin 160,
    normalizedMinor 132 j = minorTable 132 j := by decide +kernel

private theorem normalized_row_133 : ∀ j : Fin 160,
    normalizedMinor 133 j = minorTable 133 j := by decide +kernel

private theorem normalized_row_134 : ∀ j : Fin 160,
    normalizedMinor 134 j = minorTable 134 j := by decide +kernel

private theorem normalized_row_135 : ∀ j : Fin 160,
    normalizedMinor 135 j = minorTable 135 j := by decide +kernel

private theorem normalized_row_136 : ∀ j : Fin 160,
    normalizedMinor 136 j = minorTable 136 j := by decide +kernel

private theorem normalized_row_137 : ∀ j : Fin 160,
    normalizedMinor 137 j = minorTable 137 j := by decide +kernel

private theorem normalized_row_138 : ∀ j : Fin 160,
    normalizedMinor 138 j = minorTable 138 j := by decide +kernel

private theorem normalized_row_139 : ∀ j : Fin 160,
    normalizedMinor 139 j = minorTable 139 j := by decide +kernel

private theorem normalized_row_140 : ∀ j : Fin 160,
    normalizedMinor 140 j = minorTable 140 j := by decide +kernel

private theorem normalized_row_141 : ∀ j : Fin 160,
    normalizedMinor 141 j = minorTable 141 j := by decide +kernel

private theorem normalized_row_142 : ∀ j : Fin 160,
    normalizedMinor 142 j = minorTable 142 j := by decide +kernel

private theorem normalized_row_143 : ∀ j : Fin 160,
    normalizedMinor 143 j = minorTable 143 j := by decide +kernel

private theorem normalized_row_144 : ∀ j : Fin 160,
    normalizedMinor 144 j = minorTable 144 j := by decide +kernel

private theorem normalized_row_145 : ∀ j : Fin 160,
    normalizedMinor 145 j = minorTable 145 j := by decide +kernel

private theorem normalized_row_146 : ∀ j : Fin 160,
    normalizedMinor 146 j = minorTable 146 j := by decide +kernel

private theorem normalized_row_147 : ∀ j : Fin 160,
    normalizedMinor 147 j = minorTable 147 j := by decide +kernel

private theorem normalized_row_148 : ∀ j : Fin 160,
    normalizedMinor 148 j = minorTable 148 j := by decide +kernel

private theorem normalized_row_149 : ∀ j : Fin 160,
    normalizedMinor 149 j = minorTable 149 j := by decide +kernel

private theorem normalized_row_150 : ∀ j : Fin 160,
    normalizedMinor 150 j = minorTable 150 j := by decide +kernel

private theorem normalized_row_151 : ∀ j : Fin 160,
    normalizedMinor 151 j = minorTable 151 j := by decide +kernel

private theorem normalized_row_152 : ∀ j : Fin 160,
    normalizedMinor 152 j = minorTable 152 j := by decide +kernel

private theorem normalized_row_153 : ∀ j : Fin 160,
    normalizedMinor 153 j = minorTable 153 j := by decide +kernel

private theorem normalized_row_154 : ∀ j : Fin 160,
    normalizedMinor 154 j = minorTable 154 j := by decide +kernel

private theorem normalized_row_155 : ∀ j : Fin 160,
    normalizedMinor 155 j = minorTable 155 j := by decide +kernel

private theorem normalized_row_156 : ∀ j : Fin 160,
    normalizedMinor 156 j = minorTable 156 j := by decide +kernel

private theorem normalized_row_157 : ∀ j : Fin 160,
    normalizedMinor 157 j = minorTable 157 j := by decide +kernel

private theorem normalized_row_158 : ∀ j : Fin 160,
    normalizedMinor 158 j = minorTable 158 j := by decide +kernel

private theorem normalized_row_159 : ∀ j : Fin 160,
    normalizedMinor 159 j = minorTable 159 j := by decide +kernel

theorem normalizedMinor_eq_table : normalizedMinor = minorTable := by
  apply Matrix.ext
  intro i
  fin_cases i
  · exact normalized_row_0
  · exact normalized_row_1
  · exact normalized_row_2
  · exact normalized_row_3
  · exact normalized_row_4
  · exact normalized_row_5
  · exact normalized_row_6
  · exact normalized_row_7
  · exact normalized_row_8
  · exact normalized_row_9
  · exact normalized_row_10
  · exact normalized_row_11
  · exact normalized_row_12
  · exact normalized_row_13
  · exact normalized_row_14
  · exact normalized_row_15
  · exact normalized_row_16
  · exact normalized_row_17
  · exact normalized_row_18
  · exact normalized_row_19
  · exact normalized_row_20
  · exact normalized_row_21
  · exact normalized_row_22
  · exact normalized_row_23
  · exact normalized_row_24
  · exact normalized_row_25
  · exact normalized_row_26
  · exact normalized_row_27
  · exact normalized_row_28
  · exact normalized_row_29
  · exact normalized_row_30
  · exact normalized_row_31
  · exact normalized_row_32
  · exact normalized_row_33
  · exact normalized_row_34
  · exact normalized_row_35
  · exact normalized_row_36
  · exact normalized_row_37
  · exact normalized_row_38
  · exact normalized_row_39
  · exact normalized_row_40
  · exact normalized_row_41
  · exact normalized_row_42
  · exact normalized_row_43
  · exact normalized_row_44
  · exact normalized_row_45
  · exact normalized_row_46
  · exact normalized_row_47
  · exact normalized_row_48
  · exact normalized_row_49
  · exact normalized_row_50
  · exact normalized_row_51
  · exact normalized_row_52
  · exact normalized_row_53
  · exact normalized_row_54
  · exact normalized_row_55
  · exact normalized_row_56
  · exact normalized_row_57
  · exact normalized_row_58
  · exact normalized_row_59
  · exact normalized_row_60
  · exact normalized_row_61
  · exact normalized_row_62
  · exact normalized_row_63
  · exact normalized_row_64
  · exact normalized_row_65
  · exact normalized_row_66
  · exact normalized_row_67
  · exact normalized_row_68
  · exact normalized_row_69
  · exact normalized_row_70
  · exact normalized_row_71
  · exact normalized_row_72
  · exact normalized_row_73
  · exact normalized_row_74
  · exact normalized_row_75
  · exact normalized_row_76
  · exact normalized_row_77
  · exact normalized_row_78
  · exact normalized_row_79
  · exact normalized_row_80
  · exact normalized_row_81
  · exact normalized_row_82
  · exact normalized_row_83
  · exact normalized_row_84
  · exact normalized_row_85
  · exact normalized_row_86
  · exact normalized_row_87
  · exact normalized_row_88
  · exact normalized_row_89
  · exact normalized_row_90
  · exact normalized_row_91
  · exact normalized_row_92
  · exact normalized_row_93
  · exact normalized_row_94
  · exact normalized_row_95
  · exact normalized_row_96
  · exact normalized_row_97
  · exact normalized_row_98
  · exact normalized_row_99
  · exact normalized_row_100
  · exact normalized_row_101
  · exact normalized_row_102
  · exact normalized_row_103
  · exact normalized_row_104
  · exact normalized_row_105
  · exact normalized_row_106
  · exact normalized_row_107
  · exact normalized_row_108
  · exact normalized_row_109
  · exact normalized_row_110
  · exact normalized_row_111
  · exact normalized_row_112
  · exact normalized_row_113
  · exact normalized_row_114
  · exact normalized_row_115
  · exact normalized_row_116
  · exact normalized_row_117
  · exact normalized_row_118
  · exact normalized_row_119
  · exact normalized_row_120
  · exact normalized_row_121
  · exact normalized_row_122
  · exact normalized_row_123
  · exact normalized_row_124
  · exact normalized_row_125
  · exact normalized_row_126
  · exact normalized_row_127
  · exact normalized_row_128
  · exact normalized_row_129
  · exact normalized_row_130
  · exact normalized_row_131
  · exact normalized_row_132
  · exact normalized_row_133
  · exact normalized_row_134
  · exact normalized_row_135
  · exact normalized_row_136
  · exact normalized_row_137
  · exact normalized_row_138
  · exact normalized_row_139
  · exact normalized_row_140
  · exact normalized_row_141
  · exact normalized_row_142
  · exact normalized_row_143
  · exact normalized_row_144
  · exact normalized_row_145
  · exact normalized_row_146
  · exact normalized_row_147
  · exact normalized_row_148
  · exact normalized_row_149
  · exact normalized_row_150
  · exact normalized_row_151
  · exact normalized_row_152
  · exact normalized_row_153
  · exact normalized_row_154
  · exact normalized_row_155
  · exact normalized_row_156
  · exact normalized_row_157
  · exact normalized_row_158
  · exact normalized_row_159

theorem minor_eq_table : minor 1 1 = minorTable :=
  minor_normalization.trans normalizedMinor_eq_table

theorem witness_original_product : leftInverseWitness * minor 1 1 = (1 : M 160) := by
  rw [minor_eq_table, witness_product]

theorem original_minor_nonzero : (minor 1 1).det ≠ 0 := by
  intro h
  have hd := congrArg Matrix.det witness_original_product
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at hd
  exact (by decide +kernel : (0 : F) ≠ 1) hd

end Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
