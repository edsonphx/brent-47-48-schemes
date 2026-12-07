import Brent.Paper2.CoreData.TangentVector0
import Brent.Paper2.CoreData.TangentVector1
import Brent.Paper2.CoreData.TangentVector2
import Brent.Paper2.CoreData.TangentVector3
import Brent.Paper2.Residual.ModularMinor
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B0
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B1
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B2
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B3
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B4
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B5
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B6
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B7
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B8
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B9
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B10
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B11
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B12
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B13
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B14
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B15
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B16
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B17
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B18
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B19
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B20
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B21
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B22
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B23
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B24
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B25
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B26
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B27
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B28
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B29
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B30
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B31
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B32
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B33
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B34
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B35
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B36
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B37
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B38
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B39
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B40
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B41
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B42
import Brent.Paper2.CoreData.AnchoredTangentBlocks.B43
import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded

def T : Matrix (Fin 352) (Fin 4) Int := fun i j => ![v0,v1,v2,v3] j i

theorem product_zero : J*T=0 := by
  ext e j
  fin_cases j
  · exact annihilates0 e
  · exact annihilates1 e
  · exact annihilates2 e
  · exact annihilates3 e

theorem pivot_entries : ∀ i j : Fin 4,
    T (pivot i) j = if i=j then 4 else 0 := by decide +kernel

def trace : Trace 352 512 348 := build 3 original

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem packed_original (i : Fin 352) : pack 3 (original i) = packedSource i := by
  fin_cases i
  · exact packed_0
  · exact packed_1
  · exact packed_2
  · exact packed_3
  · exact packed_4
  · exact packed_5
  · exact packed_6
  · exact packed_7
  · exact packed_8
  · exact packed_9
  · exact packed_10
  · exact packed_11
  · exact packed_12
  · exact packed_13
  · exact packed_14
  · exact packed_15
  · exact packed_16
  · exact packed_17
  · exact packed_18
  · exact packed_19
  · exact packed_20
  · exact packed_21
  · exact packed_22
  · exact packed_23
  · exact packed_24
  · exact packed_25
  · exact packed_26
  · exact packed_27
  · exact packed_28
  · exact packed_29
  · exact packed_30
  · exact packed_31
  · exact packed_32
  · exact packed_33
  · exact packed_34
  · exact packed_35
  · exact packed_36
  · exact packed_37
  · exact packed_38
  · exact packed_39
  · exact packed_40
  · exact packed_41
  · exact packed_42
  · exact packed_43
  · exact packed_44
  · exact packed_45
  · exact packed_46
  · exact packed_47
  · exact packed_48
  · exact packed_49
  · exact packed_50
  · exact packed_51
  · exact packed_52
  · exact packed_53
  · exact packed_54
  · exact packed_55
  · exact packed_56
  · exact packed_57
  · exact packed_58
  · exact packed_59
  · exact packed_60
  · exact packed_61
  · exact packed_62
  · exact packed_63
  · exact packed_64
  · exact packed_65
  · exact packed_66
  · exact packed_67
  · exact packed_68
  · exact packed_69
  · exact packed_70
  · exact packed_71
  · exact packed_72
  · exact packed_73
  · exact packed_74
  · exact packed_75
  · exact packed_76
  · exact packed_77
  · exact packed_78
  · exact packed_79
  · exact packed_80
  · exact packed_81
  · exact packed_82
  · exact packed_83
  · exact packed_84
  · exact packed_85
  · exact packed_86
  · exact packed_87
  · exact packed_88
  · exact packed_89
  · exact packed_90
  · exact packed_91
  · exact packed_92
  · exact packed_93
  · exact packed_94
  · exact packed_95
  · exact packed_96
  · exact packed_97
  · exact packed_98
  · exact packed_99
  · exact packed_100
  · exact packed_101
  · exact packed_102
  · exact packed_103
  · exact packed_104
  · exact packed_105
  · exact packed_106
  · exact packed_107
  · exact packed_108
  · exact packed_109
  · exact packed_110
  · exact packed_111
  · exact packed_112
  · exact packed_113
  · exact packed_114
  · exact packed_115
  · exact packed_116
  · exact packed_117
  · exact packed_118
  · exact packed_119
  · exact packed_120
  · exact packed_121
  · exact packed_122
  · exact packed_123
  · exact packed_124
  · exact packed_125
  · exact packed_126
  · exact packed_127
  · exact packed_128
  · exact packed_129
  · exact packed_130
  · exact packed_131
  · exact packed_132
  · exact packed_133
  · exact packed_134
  · exact packed_135
  · exact packed_136
  · exact packed_137
  · exact packed_138
  · exact packed_139
  · exact packed_140
  · exact packed_141
  · exact packed_142
  · exact packed_143
  · exact packed_144
  · exact packed_145
  · exact packed_146
  · exact packed_147
  · exact packed_148
  · exact packed_149
  · exact packed_150
  · exact packed_151
  · exact packed_152
  · exact packed_153
  · exact packed_154
  · exact packed_155
  · exact packed_156
  · exact packed_157
  · exact packed_158
  · exact packed_159
  · exact packed_160
  · exact packed_161
  · exact packed_162
  · exact packed_163
  · exact packed_164
  · exact packed_165
  · exact packed_166
  · exact packed_167
  · exact packed_168
  · exact packed_169
  · exact packed_170
  · exact packed_171
  · exact packed_172
  · exact packed_173
  · exact packed_174
  · exact packed_175
  · exact packed_176
  · exact packed_177
  · exact packed_178
  · exact packed_179
  · exact packed_180
  · exact packed_181
  · exact packed_182
  · exact packed_183
  · exact packed_184
  · exact packed_185
  · exact packed_186
  · exact packed_187
  · exact packed_188
  · exact packed_189
  · exact packed_190
  · exact packed_191
  · exact packed_192
  · exact packed_193
  · exact packed_194
  · exact packed_195
  · exact packed_196
  · exact packed_197
  · exact packed_198
  · exact packed_199
  · exact packed_200
  · exact packed_201
  · exact packed_202
  · exact packed_203
  · exact packed_204
  · exact packed_205
  · exact packed_206
  · exact packed_207
  · exact packed_208
  · exact packed_209
  · exact packed_210
  · exact packed_211
  · exact packed_212
  · exact packed_213
  · exact packed_214
  · exact packed_215
  · exact packed_216
  · exact packed_217
  · exact packed_218
  · exact packed_219
  · exact packed_220
  · exact packed_221
  · exact packed_222
  · exact packed_223
  · exact packed_224
  · exact packed_225
  · exact packed_226
  · exact packed_227
  · exact packed_228
  · exact packed_229
  · exact packed_230
  · exact packed_231
  · exact packed_232
  · exact packed_233
  · exact packed_234
  · exact packed_235
  · exact packed_236
  · exact packed_237
  · exact packed_238
  · exact packed_239
  · exact packed_240
  · exact packed_241
  · exact packed_242
  · exact packed_243
  · exact packed_244
  · exact packed_245
  · exact packed_246
  · exact packed_247
  · exact packed_248
  · exact packed_249
  · exact packed_250
  · exact packed_251
  · exact packed_252
  · exact packed_253
  · exact packed_254
  · exact packed_255
  · exact packed_256
  · exact packed_257
  · exact packed_258
  · exact packed_259
  · exact packed_260
  · exact packed_261
  · exact packed_262
  · exact packed_263
  · exact packed_264
  · exact packed_265
  · exact packed_266
  · exact packed_267
  · exact packed_268
  · exact packed_269
  · exact packed_270
  · exact packed_271
  · exact packed_272
  · exact packed_273
  · exact packed_274
  · exact packed_275
  · exact packed_276
  · exact packed_277
  · exact packed_278
  · exact packed_279
  · exact packed_280
  · exact packed_281
  · exact packed_282
  · exact packed_283
  · exact packed_284
  · exact packed_285
  · exact packed_286
  · exact packed_287
  · exact packed_288
  · exact packed_289
  · exact packed_290
  · exact packed_291
  · exact packed_292
  · exact packed_293
  · exact packed_294
  · exact packed_295
  · exact packed_296
  · exact packed_297
  · exact packed_298
  · exact packed_299
  · exact packed_300
  · exact packed_301
  · exact packed_302
  · exact packed_303
  · exact packed_304
  · exact packed_305
  · exact packed_306
  · exact packed_307
  · exact packed_308
  · exact packed_309
  · exact packed_310
  · exact packed_311
  · exact packed_312
  · exact packed_313
  · exact packed_314
  · exact packed_315
  · exact packed_316
  · exact packed_317
  · exact packed_318
  · exact packed_319
  · exact packed_320
  · exact packed_321
  · exact packed_322
  · exact packed_323
  · exact packed_324
  · exact packed_325
  · exact packed_326
  · exact packed_327
  · exact packed_328
  · exact packed_329
  · exact packed_330
  · exact packed_331
  · exact packed_332
  · exact packed_333
  · exact packed_334
  · exact packed_335
  · exact packed_336
  · exact packed_337
  · exact packed_338
  · exact packed_339
  · exact packed_340
  · exact packed_341
  · exact packed_342
  · exact packed_343
  · exact packed_344
  · exact packed_345
  · exact packed_346
  · exact packed_347
  · exact packed_348
  · exact packed_349
  · exact packed_350
  · exact packed_351

private theorem replay_binding : runRows 3 512 sourceNat (List.range 352) (state 0) = state 352 := by
  rw [show List.range 352 = List.range' 0 8 ++ List.range' 8 8 ++ List.range' 16 8 ++ List.range' 24 8 ++ List.range' 32 8 ++ List.range' 40 8 ++ List.range' 48 8 ++ List.range' 56 8 ++ List.range' 64 8 ++ List.range' 72 8 ++ List.range' 80 8 ++ List.range' 88 8 ++ List.range' 96 8 ++ List.range' 104 8 ++ List.range' 112 8 ++ List.range' 120 8 ++ List.range' 128 8 ++ List.range' 136 8 ++ List.range' 144 8 ++ List.range' 152 8 ++ List.range' 160 8 ++ List.range' 168 8 ++ List.range' 176 8 ++ List.range' 184 8 ++ List.range' 192 8 ++ List.range' 200 8 ++ List.range' 208 8 ++ List.range' 216 8 ++ List.range' 224 8 ++ List.range' 232 8 ++ List.range' 240 8 ++ List.range' 248 8 ++ List.range' 256 8 ++ List.range' 264 8 ++ List.range' 272 8 ++ List.range' 280 8 ++ List.range' 288 8 ++ List.range' 296 8 ++ List.range' 304 8 ++ List.range' 312 8 ++ List.range' 320 8 ++ List.range' 328 8 ++ List.range' 336 8 ++ List.range' 344 8 from by decide]
  rw [runRows_append,checkpoint_0]
  rw [runRows_append,checkpoint_1]
  rw [runRows_append,checkpoint_2]
  rw [runRows_append,checkpoint_3]
  rw [runRows_append,checkpoint_4]
  rw [runRows_append,checkpoint_5]
  rw [runRows_append,checkpoint_6]
  rw [runRows_append,checkpoint_7]
  rw [runRows_append,checkpoint_8]
  rw [runRows_append,checkpoint_9]
  rw [runRows_append,checkpoint_10]
  rw [runRows_append,checkpoint_11]
  rw [runRows_append,checkpoint_12]
  rw [runRows_append,checkpoint_13]
  rw [runRows_append,checkpoint_14]
  rw [runRows_append,checkpoint_15]
  rw [runRows_append,checkpoint_16]
  rw [runRows_append,checkpoint_17]
  rw [runRows_append,checkpoint_18]
  rw [runRows_append,checkpoint_19]
  rw [runRows_append,checkpoint_20]
  rw [runRows_append,checkpoint_21]
  rw [runRows_append,checkpoint_22]
  rw [runRows_append,checkpoint_23]
  rw [runRows_append,checkpoint_24]
  rw [runRows_append,checkpoint_25]
  rw [runRows_append,checkpoint_26]
  rw [runRows_append,checkpoint_27]
  rw [runRows_append,checkpoint_28]
  rw [runRows_append,checkpoint_29]
  rw [runRows_append,checkpoint_30]
  rw [runRows_append,checkpoint_31]
  rw [runRows_append,checkpoint_32]
  rw [runRows_append,checkpoint_33]
  rw [runRows_append,checkpoint_34]
  rw [runRows_append,checkpoint_35]
  rw [runRows_append,checkpoint_36]
  rw [runRows_append,checkpoint_37]
  rw [runRows_append,checkpoint_38]
  rw [runRows_append,checkpoint_39]
  rw [runRows_append,checkpoint_40]
  rw [runRows_append,checkpoint_41]
  rw [runRows_append,checkpoint_42]
  exact checkpoint_43

private theorem raw_binding : buildRaw 3 512 original = rawWitness := by
  rw [buildRaw_eq_runRows,← state_zero]
  calc
    _ = runRows 3 512 sourceNat (List.range 352) (state 0) := by
      apply runRows_congr
      intro i hi
      exact packed_original (Fin.ofNat 352 i)
    _ = state 352 := replay_binding
    _ = rawWitness := state_full

private theorem trace_eq_bounded : trace = boundedTrace := by
  unfold trace build
  rw [raw_binding,traceOfRaw_eq_bounded]

theorem steps : ∀ i : Fin 352, checkStep 3 original trace i=true := by
  rw [trace_eq_bounded]
  intro i
  fin_cases i
  · exact step_0
  · exact step_1
  · exact step_2
  · exact step_3
  · exact step_4
  · exact step_5
  · exact step_6
  · exact step_7
  · exact step_8
  · exact step_9
  · exact step_10
  · exact step_11
  · exact step_12
  · exact step_13
  · exact step_14
  · exact step_15
  · exact step_16
  · exact step_17
  · exact step_18
  · exact step_19
  · exact step_20
  · exact step_21
  · exact step_22
  · exact step_23
  · exact step_24
  · exact step_25
  · exact step_26
  · exact step_27
  · exact step_28
  · exact step_29
  · exact step_30
  · exact step_31
  · exact step_32
  · exact step_33
  · exact step_34
  · exact step_35
  · exact step_36
  · exact step_37
  · exact step_38
  · exact step_39
  · exact step_40
  · exact step_41
  · exact step_42
  · exact step_43
  · exact step_44
  · exact step_45
  · exact step_46
  · exact step_47
  · exact step_48
  · exact step_49
  · exact step_50
  · exact step_51
  · exact step_52
  · exact step_53
  · exact step_54
  · exact step_55
  · exact step_56
  · exact step_57
  · exact step_58
  · exact step_59
  · exact step_60
  · exact step_61
  · exact step_62
  · exact step_63
  · exact step_64
  · exact step_65
  · exact step_66
  · exact step_67
  · exact step_68
  · exact step_69
  · exact step_70
  · exact step_71
  · exact step_72
  · exact step_73
  · exact step_74
  · exact step_75
  · exact step_76
  · exact step_77
  · exact step_78
  · exact step_79
  · exact step_80
  · exact step_81
  · exact step_82
  · exact step_83
  · exact step_84
  · exact step_85
  · exact step_86
  · exact step_87
  · exact step_88
  · exact step_89
  · exact step_90
  · exact step_91
  · exact step_92
  · exact step_93
  · exact step_94
  · exact step_95
  · exact step_96
  · exact step_97
  · exact step_98
  · exact step_99
  · exact step_100
  · exact step_101
  · exact step_102
  · exact step_103
  · exact step_104
  · exact step_105
  · exact step_106
  · exact step_107
  · exact step_108
  · exact step_109
  · exact step_110
  · exact step_111
  · exact step_112
  · exact step_113
  · exact step_114
  · exact step_115
  · exact step_116
  · exact step_117
  · exact step_118
  · exact step_119
  · exact step_120
  · exact step_121
  · exact step_122
  · exact step_123
  · exact step_124
  · exact step_125
  · exact step_126
  · exact step_127
  · exact step_128
  · exact step_129
  · exact step_130
  · exact step_131
  · exact step_132
  · exact step_133
  · exact step_134
  · exact step_135
  · exact step_136
  · exact step_137
  · exact step_138
  · exact step_139
  · exact step_140
  · exact step_141
  · exact step_142
  · exact step_143
  · exact step_144
  · exact step_145
  · exact step_146
  · exact step_147
  · exact step_148
  · exact step_149
  · exact step_150
  · exact step_151
  · exact step_152
  · exact step_153
  · exact step_154
  · exact step_155
  · exact step_156
  · exact step_157
  · exact step_158
  · exact step_159
  · exact step_160
  · exact step_161
  · exact step_162
  · exact step_163
  · exact step_164
  · exact step_165
  · exact step_166
  · exact step_167
  · exact step_168
  · exact step_169
  · exact step_170
  · exact step_171
  · exact step_172
  · exact step_173
  · exact step_174
  · exact step_175
  · exact step_176
  · exact step_177
  · exact step_178
  · exact step_179
  · exact step_180
  · exact step_181
  · exact step_182
  · exact step_183
  · exact step_184
  · exact step_185
  · exact step_186
  · exact step_187
  · exact step_188
  · exact step_189
  · exact step_190
  · exact step_191
  · exact step_192
  · exact step_193
  · exact step_194
  · exact step_195
  · exact step_196
  · exact step_197
  · exact step_198
  · exact step_199
  · exact step_200
  · exact step_201
  · exact step_202
  · exact step_203
  · exact step_204
  · exact step_205
  · exact step_206
  · exact step_207
  · exact step_208
  · exact step_209
  · exact step_210
  · exact step_211
  · exact step_212
  · exact step_213
  · exact step_214
  · exact step_215
  · exact step_216
  · exact step_217
  · exact step_218
  · exact step_219
  · exact step_220
  · exact step_221
  · exact step_222
  · exact step_223
  · exact step_224
  · exact step_225
  · exact step_226
  · exact step_227
  · exact step_228
  · exact step_229
  · exact step_230
  · exact step_231
  · exact step_232
  · exact step_233
  · exact step_234
  · exact step_235
  · exact step_236
  · exact step_237
  · exact step_238
  · exact step_239
  · exact step_240
  · exact step_241
  · exact step_242
  · exact step_243
  · exact step_244
  · exact step_245
  · exact step_246
  · exact step_247
  · exact step_248
  · exact step_249
  · exact step_250
  · exact step_251
  · exact step_252
  · exact step_253
  · exact step_254
  · exact step_255
  · exact step_256
  · exact step_257
  · exact step_258
  · exact step_259
  · exact step_260
  · exact step_261
  · exact step_262
  · exact step_263
  · exact step_264
  · exact step_265
  · exact step_266
  · exact step_267
  · exact step_268
  · exact step_269
  · exact step_270
  · exact step_271
  · exact step_272
  · exact step_273
  · exact step_274
  · exact step_275
  · exact step_276
  · exact step_277
  · exact step_278
  · exact step_279
  · exact step_280
  · exact step_281
  · exact step_282
  · exact step_283
  · exact step_284
  · exact step_285
  · exact step_286
  · exact step_287
  · exact step_288
  · exact step_289
  · exact step_290
  · exact step_291
  · exact step_292
  · exact step_293
  · exact step_294
  · exact step_295
  · exact step_296
  · exact step_297
  · exact step_298
  · exact step_299
  · exact step_300
  · exact step_301
  · exact step_302
  · exact step_303
  · exact step_304
  · exact step_305
  · exact step_306
  · exact step_307
  · exact step_308
  · exact step_309
  · exact step_310
  · exact step_311
  · exact step_312
  · exact step_313
  · exact step_314
  · exact step_315
  · exact step_316
  · exact step_317
  · exact step_318
  · exact step_319
  · exact step_320
  · exact step_321
  · exact step_322
  · exact step_323
  · exact step_324
  · exact step_325
  · exact step_326
  · exact step_327
  · exact step_328
  · exact step_329
  · exact step_330
  · exact step_331
  · exact step_332
  · exact step_333
  · exact step_334
  · exact step_335
  · exact step_336
  · exact step_337
  · exact step_338
  · exact step_339
  · exact step_340
  · exact step_341
  · exact step_342
  · exact step_343
  · exact step_344
  · exact step_345
  · exact step_346
  · exact step_347
  · exact step_348
  · exact step_349
  · exact step_350
  · exact step_351

private theorem pivots_0 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (0+j.val)) = true := by decide +kernel

private theorem pivots_1 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (8+j.val)) = true := by decide +kernel

private theorem pivots_2 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (16+j.val)) = true := by decide +kernel

private theorem pivots_3 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (24+j.val)) = true := by decide +kernel

private theorem pivots_4 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (32+j.val)) = true := by decide +kernel

private theorem pivots_5 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (40+j.val)) = true := by decide +kernel

private theorem pivots_6 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (48+j.val)) = true := by decide +kernel

private theorem pivots_7 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (56+j.val)) = true := by decide +kernel

private theorem pivots_8 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (64+j.val)) = true := by decide +kernel

private theorem pivots_9 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (72+j.val)) = true := by decide +kernel

private theorem pivots_10 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (80+j.val)) = true := by decide +kernel

private theorem pivots_11 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (88+j.val)) = true := by decide +kernel

private theorem pivots_12 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (96+j.val)) = true := by decide +kernel

private theorem pivots_13 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (104+j.val)) = true := by decide +kernel

private theorem pivots_14 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (112+j.val)) = true := by decide +kernel

private theorem pivots_15 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (120+j.val)) = true := by decide +kernel

private theorem pivots_16 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (128+j.val)) = true := by decide +kernel

private theorem pivots_17 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (136+j.val)) = true := by decide +kernel

private theorem pivots_18 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (144+j.val)) = true := by decide +kernel

private theorem pivots_19 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (152+j.val)) = true := by decide +kernel

private theorem pivots_20 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (160+j.val)) = true := by decide +kernel

private theorem pivots_21 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (168+j.val)) = true := by decide +kernel

private theorem pivots_22 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (176+j.val)) = true := by decide +kernel

private theorem pivots_23 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (184+j.val)) = true := by decide +kernel

private theorem pivots_24 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (192+j.val)) = true := by decide +kernel

private theorem pivots_25 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (200+j.val)) = true := by decide +kernel

private theorem pivots_26 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (208+j.val)) = true := by decide +kernel

private theorem pivots_27 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (216+j.val)) = true := by decide +kernel

private theorem pivots_28 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (224+j.val)) = true := by decide +kernel

private theorem pivots_29 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (232+j.val)) = true := by decide +kernel

private theorem pivots_30 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (240+j.val)) = true := by decide +kernel

private theorem pivots_31 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (248+j.val)) = true := by decide +kernel

private theorem pivots_32 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (256+j.val)) = true := by decide +kernel

private theorem pivots_33 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (264+j.val)) = true := by decide +kernel

private theorem pivots_34 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (272+j.val)) = true := by decide +kernel

private theorem pivots_35 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (280+j.val)) = true := by decide +kernel

private theorem pivots_36 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (288+j.val)) = true := by decide +kernel

private theorem pivots_37 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (296+j.val)) = true := by decide +kernel

private theorem pivots_38 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (304+j.val)) = true := by decide +kernel

private theorem pivots_39 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (312+j.val)) = true := by decide +kernel

private theorem pivots_40 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (320+j.val)) = true := by decide +kernel

private theorem pivots_41 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (328+j.val)) = true := by decide +kernel

private theorem pivots_42 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (336+j.val)) = true := by decide +kernel

private theorem pivots_43 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 348 (344+j.val)) = true := by decide +kernel

theorem pivots : ∀ i : Fin 348, checkPivot 3 trace i=true := by
  rw [trace_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 44 (by decide)
  intro b
  fin_cases b
  · exact pivots_0
  · exact pivots_1
  · exact pivots_2
  · exact pivots_3
  · exact pivots_4
  · exact pivots_5
  · exact pivots_6
  · exact pivots_7
  · exact pivots_8
  · exact pivots_9
  · exact pivots_10
  · exact pivots_11
  · exact pivots_12
  · exact pivots_13
  · exact pivots_14
  · exact pivots_15
  · exact pivots_16
  · exact pivots_17
  · exact pivots_18
  · exact pivots_19
  · exact pivots_20
  · exact pivots_21
  · exact pivots_22
  · exact pivots_23
  · exact pivots_24
  · exact pivots_25
  · exact pivots_26
  · exact pivots_27
  · exact pivots_28
  · exact pivots_29
  · exact pivots_30
  · exact pivots_31
  · exact pivots_32
  · exact pivots_33
  · exact pivots_34
  · exact pivots_35
  · exact pivots_36
  · exact pivots_37
  · exact pivots_38
  · exact pivots_39
  · exact pivots_40
  · exact pivots_41
  · exact pivots_42
  · exact pivots_43

private theorem cover_0 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (0+j.val)) = true := by decide +kernel

private theorem cover_1 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (8+j.val)) = true := by decide +kernel

private theorem cover_2 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (16+j.val)) = true := by decide +kernel

private theorem cover_3 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (24+j.val)) = true := by decide +kernel

private theorem cover_4 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (32+j.val)) = true := by decide +kernel

private theorem cover_5 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (40+j.val)) = true := by decide +kernel

private theorem cover_6 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (48+j.val)) = true := by decide +kernel

private theorem cover_7 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (56+j.val)) = true := by decide +kernel

private theorem cover_8 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (64+j.val)) = true := by decide +kernel

private theorem cover_9 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (72+j.val)) = true := by decide +kernel

private theorem cover_10 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (80+j.val)) = true := by decide +kernel

private theorem cover_11 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (88+j.val)) = true := by decide +kernel

private theorem cover_12 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (96+j.val)) = true := by decide +kernel

private theorem cover_13 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (104+j.val)) = true := by decide +kernel

private theorem cover_14 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (112+j.val)) = true := by decide +kernel

private theorem cover_15 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (120+j.val)) = true := by decide +kernel

private theorem cover_16 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (128+j.val)) = true := by decide +kernel

private theorem cover_17 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (136+j.val)) = true := by decide +kernel

private theorem cover_18 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (144+j.val)) = true := by decide +kernel

private theorem cover_19 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (152+j.val)) = true := by decide +kernel

private theorem cover_20 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (160+j.val)) = true := by decide +kernel

private theorem cover_21 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (168+j.val)) = true := by decide +kernel

private theorem cover_22 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (176+j.val)) = true := by decide +kernel

private theorem cover_23 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (184+j.val)) = true := by decide +kernel

private theorem cover_24 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (192+j.val)) = true := by decide +kernel

private theorem cover_25 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (200+j.val)) = true := by decide +kernel

private theorem cover_26 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (208+j.val)) = true := by decide +kernel

private theorem cover_27 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (216+j.val)) = true := by decide +kernel

private theorem cover_28 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (224+j.val)) = true := by decide +kernel

private theorem cover_29 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (232+j.val)) = true := by decide +kernel

private theorem cover_30 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (240+j.val)) = true := by decide +kernel

private theorem cover_31 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (248+j.val)) = true := by decide +kernel

private theorem cover_32 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (256+j.val)) = true := by decide +kernel

private theorem cover_33 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (264+j.val)) = true := by decide +kernel

private theorem cover_34 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (272+j.val)) = true := by decide +kernel

private theorem cover_35 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (280+j.val)) = true := by decide +kernel

private theorem cover_36 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (288+j.val)) = true := by decide +kernel

private theorem cover_37 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (296+j.val)) = true := by decide +kernel

private theorem cover_38 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (304+j.val)) = true := by decide +kernel

private theorem cover_39 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (312+j.val)) = true := by decide +kernel

private theorem cover_40 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (320+j.val)) = true := by decide +kernel

private theorem cover_41 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (328+j.val)) = true := by decide +kernel

private theorem cover_42 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (336+j.val)) = true := by decide +kernel

private theorem cover_43 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 352 (344+j.val)) = true := by decide +kernel

theorem cover : ∀ i : Fin 352, checkCover trace i=true := by
  rw [trace_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 44 (by decide)
  intro b
  fin_cases b
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
  · exact cover_21
  · exact cover_22
  · exact cover_23
  · exact cover_24
  · exact cover_25
  · exact cover_26
  · exact cover_27
  · exact cover_28
  · exact cover_29
  · exact cover_30
  · exact cover_31
  · exact cover_32
  · exact cover_33
  · exact cover_34
  · exact cover_35
  · exact cover_36
  · exact cover_37
  · exact cover_38
  · exact cover_39
  · exact cover_40
  · exact cover_41
  · exact cover_42
  · exact cover_43

private theorem order_0 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (0+j.val)) = true := by decide +kernel

private theorem order_1 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (8+j.val)) = true := by decide +kernel

private theorem order_2 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (16+j.val)) = true := by decide +kernel

private theorem order_3 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (24+j.val)) = true := by decide +kernel

private theorem order_4 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (32+j.val)) = true := by decide +kernel

private theorem order_5 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (40+j.val)) = true := by decide +kernel

private theorem order_6 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (48+j.val)) = true := by decide +kernel

private theorem order_7 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (56+j.val)) = true := by decide +kernel

private theorem order_8 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (64+j.val)) = true := by decide +kernel

private theorem order_9 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (72+j.val)) = true := by decide +kernel

private theorem order_10 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (80+j.val)) = true := by decide +kernel

private theorem order_11 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (88+j.val)) = true := by decide +kernel

private theorem order_12 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (96+j.val)) = true := by decide +kernel

private theorem order_13 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (104+j.val)) = true := by decide +kernel

private theorem order_14 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (112+j.val)) = true := by decide +kernel

private theorem order_15 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (120+j.val)) = true := by decide +kernel

private theorem order_16 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (128+j.val)) = true := by decide +kernel

private theorem order_17 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (136+j.val)) = true := by decide +kernel

private theorem order_18 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (144+j.val)) = true := by decide +kernel

private theorem order_19 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (152+j.val)) = true := by decide +kernel

private theorem order_20 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (160+j.val)) = true := by decide +kernel

private theorem order_21 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (168+j.val)) = true := by decide +kernel

private theorem order_22 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (176+j.val)) = true := by decide +kernel

private theorem order_23 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (184+j.val)) = true := by decide +kernel

private theorem order_24 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (192+j.val)) = true := by decide +kernel

private theorem order_25 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (200+j.val)) = true := by decide +kernel

private theorem order_26 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (208+j.val)) = true := by decide +kernel

private theorem order_27 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (216+j.val)) = true := by decide +kernel

private theorem order_28 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (224+j.val)) = true := by decide +kernel

private theorem order_29 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (232+j.val)) = true := by decide +kernel

private theorem order_30 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (240+j.val)) = true := by decide +kernel

private theorem order_31 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (248+j.val)) = true := by decide +kernel

private theorem order_32 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (256+j.val)) = true := by decide +kernel

private theorem order_33 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (264+j.val)) = true := by decide +kernel

private theorem order_34 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (272+j.val)) = true := by decide +kernel

private theorem order_35 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (280+j.val)) = true := by decide +kernel

private theorem order_36 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (288+j.val)) = true := by decide +kernel

private theorem order_37 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (296+j.val)) = true := by decide +kernel

private theorem order_38 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (304+j.val)) = true := by decide +kernel

private theorem order_39 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (312+j.val)) = true := by decide +kernel

private theorem order_40 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (320+j.val)) = true := by decide +kernel

private theorem order_41 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (328+j.val)) = true := by decide +kernel

private theorem order_42 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (336+j.val)) = true := by decide +kernel

private theorem order_43 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 347 (344+j.val)) = true := by decide +kernel

theorem order : ∀ i : Fin 347, checkOrder trace i=true := by
  rw [trace_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 44 (by decide)
  intro b
  fin_cases b
  · exact order_0
  · exact order_1
  · exact order_2
  · exact order_3
  · exact order_4
  · exact order_5
  · exact order_6
  · exact order_7
  · exact order_8
  · exact order_9
  · exact order_10
  · exact order_11
  · exact order_12
  · exact order_13
  · exact order_14
  · exact order_15
  · exact order_16
  · exact order_17
  · exact order_18
  · exact order_19
  · exact order_20
  · exact order_21
  · exact order_22
  · exact order_23
  · exact order_24
  · exact order_25
  · exact order_26
  · exact order_27
  · exact order_28
  · exact order_29
  · exact order_30
  · exact order_31
  · exact order_32
  · exact order_33
  · exact order_34
  · exact order_35
  · exact order_36
  · exact order_37
  · exact order_38
  · exact order_39
  · exact order_40
  · exact order_41
  · exact order_42
  · exact order_43

theorem rank_mod3 : (J.map (Int.castRingHom (ZMod 3))).rank=348 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 512))
    original trace steps pivots cover (order_of_checks _ order)
  have he : (fun i : Fin 352 => SparseRow.decode (K:=ZMod 3)
      (fun e : Fin 512 => e.val) (original i)) =
      (J.map (Int.castRingHom (ZMod 3))).col := by
    funext i e
    rw [SparseRow.decode,original_entry]
    rfl
  rw [he] at h
  exact h

end Brent.Paper2.ActualCore.AnchoredTangent
