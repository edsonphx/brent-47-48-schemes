import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check00
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check01
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check02
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check03
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check04
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check05
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check06
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check07
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check08
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check09
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check10
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check11
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check12
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check13
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Check14

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_checked : ∀ i : Fin 1805,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness i = true := by
  apply RightInverse.all_of_blocks8 _ 226 (by decide)
  intro b
  fin_cases b
  · exact normal_inverse_check_0
  · exact normal_inverse_check_1
  · exact normal_inverse_check_2
  · exact normal_inverse_check_3
  · exact normal_inverse_check_4
  · exact normal_inverse_check_5
  · exact normal_inverse_check_6
  · exact normal_inverse_check_7
  · exact normal_inverse_check_8
  · exact normal_inverse_check_9
  · exact normal_inverse_check_10
  · exact normal_inverse_check_11
  · exact normal_inverse_check_12
  · exact normal_inverse_check_13
  · exact normal_inverse_check_14
  · exact normal_inverse_check_15
  · exact normal_inverse_check_16
  · exact normal_inverse_check_17
  · exact normal_inverse_check_18
  · exact normal_inverse_check_19
  · exact normal_inverse_check_20
  · exact normal_inverse_check_21
  · exact normal_inverse_check_22
  · exact normal_inverse_check_23
  · exact normal_inverse_check_24
  · exact normal_inverse_check_25
  · exact normal_inverse_check_26
  · exact normal_inverse_check_27
  · exact normal_inverse_check_28
  · exact normal_inverse_check_29
  · exact normal_inverse_check_30
  · exact normal_inverse_check_31
  · exact normal_inverse_check_32
  · exact normal_inverse_check_33
  · exact normal_inverse_check_34
  · exact normal_inverse_check_35
  · exact normal_inverse_check_36
  · exact normal_inverse_check_37
  · exact normal_inverse_check_38
  · exact normal_inverse_check_39
  · exact normal_inverse_check_40
  · exact normal_inverse_check_41
  · exact normal_inverse_check_42
  · exact normal_inverse_check_43
  · exact normal_inverse_check_44
  · exact normal_inverse_check_45
  · exact normal_inverse_check_46
  · exact normal_inverse_check_47
  · exact normal_inverse_check_48
  · exact normal_inverse_check_49
  · exact normal_inverse_check_50
  · exact normal_inverse_check_51
  · exact normal_inverse_check_52
  · exact normal_inverse_check_53
  · exact normal_inverse_check_54
  · exact normal_inverse_check_55
  · exact normal_inverse_check_56
  · exact normal_inverse_check_57
  · exact normal_inverse_check_58
  · exact normal_inverse_check_59
  · exact normal_inverse_check_60
  · exact normal_inverse_check_61
  · exact normal_inverse_check_62
  · exact normal_inverse_check_63
  · exact normal_inverse_check_64
  · exact normal_inverse_check_65
  · exact normal_inverse_check_66
  · exact normal_inverse_check_67
  · exact normal_inverse_check_68
  · exact normal_inverse_check_69
  · exact normal_inverse_check_70
  · exact normal_inverse_check_71
  · exact normal_inverse_check_72
  · exact normal_inverse_check_73
  · exact normal_inverse_check_74
  · exact normal_inverse_check_75
  · exact normal_inverse_check_76
  · exact normal_inverse_check_77
  · exact normal_inverse_check_78
  · exact normal_inverse_check_79
  · exact normal_inverse_check_80
  · exact normal_inverse_check_81
  · exact normal_inverse_check_82
  · exact normal_inverse_check_83
  · exact normal_inverse_check_84
  · exact normal_inverse_check_85
  · exact normal_inverse_check_86
  · exact normal_inverse_check_87
  · exact normal_inverse_check_88
  · exact normal_inverse_check_89
  · exact normal_inverse_check_90
  · exact normal_inverse_check_91
  · exact normal_inverse_check_92
  · exact normal_inverse_check_93
  · exact normal_inverse_check_94
  · exact normal_inverse_check_95
  · exact normal_inverse_check_96
  · exact normal_inverse_check_97
  · exact normal_inverse_check_98
  · exact normal_inverse_check_99
  · exact normal_inverse_check_100
  · exact normal_inverse_check_101
  · exact normal_inverse_check_102
  · exact normal_inverse_check_103
  · exact normal_inverse_check_104
  · exact normal_inverse_check_105
  · exact normal_inverse_check_106
  · exact normal_inverse_check_107
  · exact normal_inverse_check_108
  · exact normal_inverse_check_109
  · exact normal_inverse_check_110
  · exact normal_inverse_check_111
  · exact normal_inverse_check_112
  · exact normal_inverse_check_113
  · exact normal_inverse_check_114
  · exact normal_inverse_check_115
  · exact normal_inverse_check_116
  · exact normal_inverse_check_117
  · exact normal_inverse_check_118
  · exact normal_inverse_check_119
  · exact normal_inverse_check_120
  · exact normal_inverse_check_121
  · exact normal_inverse_check_122
  · exact normal_inverse_check_123
  · exact normal_inverse_check_124
  · exact normal_inverse_check_125
  · exact normal_inverse_check_126
  · exact normal_inverse_check_127
  · exact normal_inverse_check_128
  · exact normal_inverse_check_129
  · exact normal_inverse_check_130
  · exact normal_inverse_check_131
  · exact normal_inverse_check_132
  · exact normal_inverse_check_133
  · exact normal_inverse_check_134
  · exact normal_inverse_check_135
  · exact normal_inverse_check_136
  · exact normal_inverse_check_137
  · exact normal_inverse_check_138
  · exact normal_inverse_check_139
  · exact normal_inverse_check_140
  · exact normal_inverse_check_141
  · exact normal_inverse_check_142
  · exact normal_inverse_check_143
  · exact normal_inverse_check_144
  · exact normal_inverse_check_145
  · exact normal_inverse_check_146
  · exact normal_inverse_check_147
  · exact normal_inverse_check_148
  · exact normal_inverse_check_149
  · exact normal_inverse_check_150
  · exact normal_inverse_check_151
  · exact normal_inverse_check_152
  · exact normal_inverse_check_153
  · exact normal_inverse_check_154
  · exact normal_inverse_check_155
  · exact normal_inverse_check_156
  · exact normal_inverse_check_157
  · exact normal_inverse_check_158
  · exact normal_inverse_check_159
  · exact normal_inverse_check_160
  · exact normal_inverse_check_161
  · exact normal_inverse_check_162
  · exact normal_inverse_check_163
  · exact normal_inverse_check_164
  · exact normal_inverse_check_165
  · exact normal_inverse_check_166
  · exact normal_inverse_check_167
  · exact normal_inverse_check_168
  · exact normal_inverse_check_169
  · exact normal_inverse_check_170
  · exact normal_inverse_check_171
  · exact normal_inverse_check_172
  · exact normal_inverse_check_173
  · exact normal_inverse_check_174
  · exact normal_inverse_check_175
  · exact normal_inverse_check_176
  · exact normal_inverse_check_177
  · exact normal_inverse_check_178
  · exact normal_inverse_check_179
  · exact normal_inverse_check_180
  · exact normal_inverse_check_181
  · exact normal_inverse_check_182
  · exact normal_inverse_check_183
  · exact normal_inverse_check_184
  · exact normal_inverse_check_185
  · exact normal_inverse_check_186
  · exact normal_inverse_check_187
  · exact normal_inverse_check_188
  · exact normal_inverse_check_189
  · exact normal_inverse_check_190
  · exact normal_inverse_check_191
  · exact normal_inverse_check_192
  · exact normal_inverse_check_193
  · exact normal_inverse_check_194
  · exact normal_inverse_check_195
  · exact normal_inverse_check_196
  · exact normal_inverse_check_197
  · exact normal_inverse_check_198
  · exact normal_inverse_check_199
  · exact normal_inverse_check_200
  · exact normal_inverse_check_201
  · exact normal_inverse_check_202
  · exact normal_inverse_check_203
  · exact normal_inverse_check_204
  · exact normal_inverse_check_205
  · exact normal_inverse_check_206
  · exact normal_inverse_check_207
  · exact normal_inverse_check_208
  · exact normal_inverse_check_209
  · exact normal_inverse_check_210
  · exact normal_inverse_check_211
  · exact normal_inverse_check_212
  · exact normal_inverse_check_213
  · exact normal_inverse_check_214
  · exact normal_inverse_check_215
  · exact normal_inverse_check_216
  · exact normal_inverse_check_217
  · exact normal_inverse_check_218
  · exact normal_inverse_check_219
  · exact normal_inverse_check_220
  · exact normal_inverse_check_221
  · exact normal_inverse_check_222
  · exact normal_inverse_check_223
  · exact normal_inverse_check_224
  · exact normal_inverse_check_225

end Brent.Paper2.Archive.AmbientChart.Differential
