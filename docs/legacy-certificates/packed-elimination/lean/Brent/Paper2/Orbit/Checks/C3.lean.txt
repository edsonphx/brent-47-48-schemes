import Brent.Paper2.Orbit.Checks.C3.B0
import Brent.Paper2.Orbit.Checks.C3.B1
import Brent.Paper2.Orbit.Checks.C3.B2
import Brent.Paper2.Orbit.Checks.C3.B3
import Brent.Paper2.Orbit.Checks.C3.B4
import Brent.Paper2.Orbit.Checks.C3.B5

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbit_c3_steps : ∀ i : Fin 142, checkStep 2 (original .c3) witness_c3 i = true := by
  intro i
  fin_cases i
  · exact orbit_c3_step_0
  · exact orbit_c3_step_1
  · exact orbit_c3_step_2
  · exact orbit_c3_step_3
  · exact orbit_c3_step_4
  · exact orbit_c3_step_5
  · exact orbit_c3_step_6
  · exact orbit_c3_step_7
  · exact orbit_c3_step_8
  · exact orbit_c3_step_9
  · exact orbit_c3_step_10
  · exact orbit_c3_step_11
  · exact orbit_c3_step_12
  · exact orbit_c3_step_13
  · exact orbit_c3_step_14
  · exact orbit_c3_step_15
  · exact orbit_c3_step_16
  · exact orbit_c3_step_17
  · exact orbit_c3_step_18
  · exact orbit_c3_step_19
  · exact orbit_c3_step_20
  · exact orbit_c3_step_21
  · exact orbit_c3_step_22
  · exact orbit_c3_step_23
  · exact orbit_c3_step_24
  · exact orbit_c3_step_25
  · exact orbit_c3_step_26
  · exact orbit_c3_step_27
  · exact orbit_c3_step_28
  · exact orbit_c3_step_29
  · exact orbit_c3_step_30
  · exact orbit_c3_step_31
  · exact orbit_c3_step_32
  · exact orbit_c3_step_33
  · exact orbit_c3_step_34
  · exact orbit_c3_step_35
  · exact orbit_c3_step_36
  · exact orbit_c3_step_37
  · exact orbit_c3_step_38
  · exact orbit_c3_step_39
  · exact orbit_c3_step_40
  · exact orbit_c3_step_41
  · exact orbit_c3_step_42
  · exact orbit_c3_step_43
  · exact orbit_c3_step_44
  · exact orbit_c3_step_45
  · exact orbit_c3_step_46
  · exact orbit_c3_step_47
  · exact orbit_c3_step_48
  · exact orbit_c3_step_49
  · exact orbit_c3_step_50
  · exact orbit_c3_step_51
  · exact orbit_c3_step_52
  · exact orbit_c3_step_53
  · exact orbit_c3_step_54
  · exact orbit_c3_step_55
  · exact orbit_c3_step_56
  · exact orbit_c3_step_57
  · exact orbit_c3_step_58
  · exact orbit_c3_step_59
  · exact orbit_c3_step_60
  · exact orbit_c3_step_61
  · exact orbit_c3_step_62
  · exact orbit_c3_step_63
  · exact orbit_c3_step_64
  · exact orbit_c3_step_65
  · exact orbit_c3_step_66
  · exact orbit_c3_step_67
  · exact orbit_c3_step_68
  · exact orbit_c3_step_69
  · exact orbit_c3_step_70
  · exact orbit_c3_step_71
  · exact orbit_c3_step_72
  · exact orbit_c3_step_73
  · exact orbit_c3_step_74
  · exact orbit_c3_step_75
  · exact orbit_c3_step_76
  · exact orbit_c3_step_77
  · exact orbit_c3_step_78
  · exact orbit_c3_step_79
  · exact orbit_c3_step_80
  · exact orbit_c3_step_81
  · exact orbit_c3_step_82
  · exact orbit_c3_step_83
  · exact orbit_c3_step_84
  · exact orbit_c3_step_85
  · exact orbit_c3_step_86
  · exact orbit_c3_step_87
  · exact orbit_c3_step_88
  · exact orbit_c3_step_89
  · exact orbit_c3_step_90
  · exact orbit_c3_step_91
  · exact orbit_c3_step_92
  · exact orbit_c3_step_93
  · exact orbit_c3_step_94
  · exact orbit_c3_step_95
  · exact orbit_c3_step_96
  · exact orbit_c3_step_97
  · exact orbit_c3_step_98
  · exact orbit_c3_step_99
  · exact orbit_c3_step_100
  · exact orbit_c3_step_101
  · exact orbit_c3_step_102
  · exact orbit_c3_step_103
  · exact orbit_c3_step_104
  · exact orbit_c3_step_105
  · exact orbit_c3_step_106
  · exact orbit_c3_step_107
  · exact orbit_c3_step_108
  · exact orbit_c3_step_109
  · exact orbit_c3_step_110
  · exact orbit_c3_step_111
  · exact orbit_c3_step_112
  · exact orbit_c3_step_113
  · exact orbit_c3_step_114
  · exact orbit_c3_step_115
  · exact orbit_c3_step_116
  · exact orbit_c3_step_117
  · exact orbit_c3_step_118
  · exact orbit_c3_step_119
  · exact orbit_c3_step_120
  · exact orbit_c3_step_121
  · exact orbit_c3_step_122
  · exact orbit_c3_step_123
  · exact orbit_c3_step_124
  · exact orbit_c3_step_125
  · exact orbit_c3_step_126
  · exact orbit_c3_step_127
  · exact orbit_c3_step_128
  · exact orbit_c3_step_129
  · exact orbit_c3_step_130
  · exact orbit_c3_step_131
  · exact orbit_c3_step_132
  · exact orbit_c3_step_133
  · exact orbit_c3_step_134
  · exact orbit_c3_step_135
  · exact orbit_c3_step_136
  · exact orbit_c3_step_137
  · exact orbit_c3_step_138
  · exact orbit_c3_step_139
  · exact orbit_c3_step_140
  · exact orbit_c3_step_141

private theorem pivots_block0 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (0+j.val)) = true := by decide +kernel

private theorem pivots_block1 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (8+j.val)) = true := by decide +kernel

private theorem pivots_block2 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (16+j.val)) = true := by decide +kernel

private theorem pivots_block3 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (24+j.val)) = true := by decide +kernel

private theorem pivots_block4 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (32+j.val)) = true := by decide +kernel

private theorem pivots_block5 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (40+j.val)) = true := by decide +kernel

private theorem pivots_block6 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (48+j.val)) = true := by decide +kernel

private theorem pivots_block7 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (56+j.val)) = true := by decide +kernel

private theorem pivots_block8 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (64+j.val)) = true := by decide +kernel

private theorem pivots_block9 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (72+j.val)) = true := by decide +kernel

private theorem pivots_block10 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (80+j.val)) = true := by decide +kernel

private theorem pivots_block11 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (88+j.val)) = true := by decide +kernel

private theorem pivots_block12 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (96+j.val)) = true := by decide +kernel

private theorem pivots_block13 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (104+j.val)) = true := by decide +kernel

private theorem pivots_block14 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (112+j.val)) = true := by decide +kernel

private theorem pivots_block15 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (120+j.val)) = true := by decide +kernel

private theorem pivots_block16 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (128+j.val)) = true := by decide +kernel

private theorem pivots_block17 : ∀ j : Fin 8,
    checkPivot 2 witness_c3 (Fin.ofNat 139 (136+j.val)) = true := by decide +kernel

theorem orbit_c3_pivots : ∀ i : Fin 139, checkPivot 2 witness_c3 i = true := by
  apply all_of_blocks8 _ 18 (by decide)
  intro b
  fin_cases b
  · exact pivots_block0
  · exact pivots_block1
  · exact pivots_block2
  · exact pivots_block3
  · exact pivots_block4
  · exact pivots_block5
  · exact pivots_block6
  · exact pivots_block7
  · exact pivots_block8
  · exact pivots_block9
  · exact pivots_block10
  · exact pivots_block11
  · exact pivots_block12
  · exact pivots_block13
  · exact pivots_block14
  · exact pivots_block15
  · exact pivots_block16
  · exact pivots_block17

private theorem cover_block0 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (0+j.val)) = true := by decide +kernel

private theorem cover_block1 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (8+j.val)) = true := by decide +kernel

private theorem cover_block2 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (16+j.val)) = true := by decide +kernel

private theorem cover_block3 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (24+j.val)) = true := by decide +kernel

private theorem cover_block4 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (32+j.val)) = true := by decide +kernel

private theorem cover_block5 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (40+j.val)) = true := by decide +kernel

private theorem cover_block6 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (48+j.val)) = true := by decide +kernel

private theorem cover_block7 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (56+j.val)) = true := by decide +kernel

private theorem cover_block8 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (64+j.val)) = true := by decide +kernel

private theorem cover_block9 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (72+j.val)) = true := by decide +kernel

private theorem cover_block10 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (80+j.val)) = true := by decide +kernel

private theorem cover_block11 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (88+j.val)) = true := by decide +kernel

private theorem cover_block12 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (96+j.val)) = true := by decide +kernel

private theorem cover_block13 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (104+j.val)) = true := by decide +kernel

private theorem cover_block14 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (112+j.val)) = true := by decide +kernel

private theorem cover_block15 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (120+j.val)) = true := by decide +kernel

private theorem cover_block16 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (128+j.val)) = true := by decide +kernel

private theorem cover_block17 : ∀ j : Fin 8,
    checkCover witness_c3 (Fin.ofNat 142 (136+j.val)) = true := by decide +kernel

theorem orbit_c3_cover : ∀ i : Fin 142, checkCover witness_c3 i = true := by
  apply all_of_blocks8 _ 18 (by decide)
  intro b
  fin_cases b
  · exact cover_block0
  · exact cover_block1
  · exact cover_block2
  · exact cover_block3
  · exact cover_block4
  · exact cover_block5
  · exact cover_block6
  · exact cover_block7
  · exact cover_block8
  · exact cover_block9
  · exact cover_block10
  · exact cover_block11
  · exact cover_block12
  · exact cover_block13
  · exact cover_block14
  · exact cover_block15
  · exact cover_block16
  · exact cover_block17

private theorem order_block0 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (0+j.val)) = true := by decide +kernel

private theorem order_block1 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (8+j.val)) = true := by decide +kernel

private theorem order_block2 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (16+j.val)) = true := by decide +kernel

private theorem order_block3 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (24+j.val)) = true := by decide +kernel

private theorem order_block4 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (32+j.val)) = true := by decide +kernel

private theorem order_block5 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (40+j.val)) = true := by decide +kernel

private theorem order_block6 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (48+j.val)) = true := by decide +kernel

private theorem order_block7 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (56+j.val)) = true := by decide +kernel

private theorem order_block8 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (64+j.val)) = true := by decide +kernel

private theorem order_block9 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (72+j.val)) = true := by decide +kernel

private theorem order_block10 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (80+j.val)) = true := by decide +kernel

private theorem order_block11 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (88+j.val)) = true := by decide +kernel

private theorem order_block12 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (96+j.val)) = true := by decide +kernel

private theorem order_block13 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (104+j.val)) = true := by decide +kernel

private theorem order_block14 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (112+j.val)) = true := by decide +kernel

private theorem order_block15 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (120+j.val)) = true := by decide +kernel

private theorem order_block16 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (128+j.val)) = true := by decide +kernel

private theorem order_block17 : ∀ j : Fin 8,
    checkOrder witness_c3 (Fin.ofNat 138 (136+j.val)) = true := by decide +kernel

theorem orbit_c3_order : ∀ i : Fin 138, checkOrder witness_c3 i = true := by
  apply all_of_blocks8 _ 18 (by decide)
  intro b
  fin_cases b
  · exact order_block0
  · exact order_block1
  · exact order_block2
  · exact order_block3
  · exact order_block4
  · exact order_block5
  · exact order_block6
  · exact order_block7
  · exact order_block8
  · exact order_block9
  · exact order_block10
  · exact order_block11
  · exact order_block12
  · exact order_block13
  · exact order_block14
  · exact order_block15
  · exact order_block16
  · exact order_block17

end Brent.Paper2.Orbit
