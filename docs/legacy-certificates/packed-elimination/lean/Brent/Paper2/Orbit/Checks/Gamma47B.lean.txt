import Brent.Paper2.Orbit.Checks.Gamma47B.B0
import Brent.Paper2.Orbit.Checks.Gamma47B.B1
import Brent.Paper2.Orbit.Checks.Gamma47B.B2
import Brent.Paper2.Orbit.Checks.Gamma47B.B3
import Brent.Paper2.Orbit.Checks.Gamma47B.B4
import Brent.Paper2.Orbit.Checks.Gamma47B.B5

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem orbit_gamma47B_steps : ∀ i : Fin 142, checkStep 2 (original .gamma47B) witness_gamma47B i = true := by
  intro i
  fin_cases i
  · exact orbit_gamma47B_step_0
  · exact orbit_gamma47B_step_1
  · exact orbit_gamma47B_step_2
  · exact orbit_gamma47B_step_3
  · exact orbit_gamma47B_step_4
  · exact orbit_gamma47B_step_5
  · exact orbit_gamma47B_step_6
  · exact orbit_gamma47B_step_7
  · exact orbit_gamma47B_step_8
  · exact orbit_gamma47B_step_9
  · exact orbit_gamma47B_step_10
  · exact orbit_gamma47B_step_11
  · exact orbit_gamma47B_step_12
  · exact orbit_gamma47B_step_13
  · exact orbit_gamma47B_step_14
  · exact orbit_gamma47B_step_15
  · exact orbit_gamma47B_step_16
  · exact orbit_gamma47B_step_17
  · exact orbit_gamma47B_step_18
  · exact orbit_gamma47B_step_19
  · exact orbit_gamma47B_step_20
  · exact orbit_gamma47B_step_21
  · exact orbit_gamma47B_step_22
  · exact orbit_gamma47B_step_23
  · exact orbit_gamma47B_step_24
  · exact orbit_gamma47B_step_25
  · exact orbit_gamma47B_step_26
  · exact orbit_gamma47B_step_27
  · exact orbit_gamma47B_step_28
  · exact orbit_gamma47B_step_29
  · exact orbit_gamma47B_step_30
  · exact orbit_gamma47B_step_31
  · exact orbit_gamma47B_step_32
  · exact orbit_gamma47B_step_33
  · exact orbit_gamma47B_step_34
  · exact orbit_gamma47B_step_35
  · exact orbit_gamma47B_step_36
  · exact orbit_gamma47B_step_37
  · exact orbit_gamma47B_step_38
  · exact orbit_gamma47B_step_39
  · exact orbit_gamma47B_step_40
  · exact orbit_gamma47B_step_41
  · exact orbit_gamma47B_step_42
  · exact orbit_gamma47B_step_43
  · exact orbit_gamma47B_step_44
  · exact orbit_gamma47B_step_45
  · exact orbit_gamma47B_step_46
  · exact orbit_gamma47B_step_47
  · exact orbit_gamma47B_step_48
  · exact orbit_gamma47B_step_49
  · exact orbit_gamma47B_step_50
  · exact orbit_gamma47B_step_51
  · exact orbit_gamma47B_step_52
  · exact orbit_gamma47B_step_53
  · exact orbit_gamma47B_step_54
  · exact orbit_gamma47B_step_55
  · exact orbit_gamma47B_step_56
  · exact orbit_gamma47B_step_57
  · exact orbit_gamma47B_step_58
  · exact orbit_gamma47B_step_59
  · exact orbit_gamma47B_step_60
  · exact orbit_gamma47B_step_61
  · exact orbit_gamma47B_step_62
  · exact orbit_gamma47B_step_63
  · exact orbit_gamma47B_step_64
  · exact orbit_gamma47B_step_65
  · exact orbit_gamma47B_step_66
  · exact orbit_gamma47B_step_67
  · exact orbit_gamma47B_step_68
  · exact orbit_gamma47B_step_69
  · exact orbit_gamma47B_step_70
  · exact orbit_gamma47B_step_71
  · exact orbit_gamma47B_step_72
  · exact orbit_gamma47B_step_73
  · exact orbit_gamma47B_step_74
  · exact orbit_gamma47B_step_75
  · exact orbit_gamma47B_step_76
  · exact orbit_gamma47B_step_77
  · exact orbit_gamma47B_step_78
  · exact orbit_gamma47B_step_79
  · exact orbit_gamma47B_step_80
  · exact orbit_gamma47B_step_81
  · exact orbit_gamma47B_step_82
  · exact orbit_gamma47B_step_83
  · exact orbit_gamma47B_step_84
  · exact orbit_gamma47B_step_85
  · exact orbit_gamma47B_step_86
  · exact orbit_gamma47B_step_87
  · exact orbit_gamma47B_step_88
  · exact orbit_gamma47B_step_89
  · exact orbit_gamma47B_step_90
  · exact orbit_gamma47B_step_91
  · exact orbit_gamma47B_step_92
  · exact orbit_gamma47B_step_93
  · exact orbit_gamma47B_step_94
  · exact orbit_gamma47B_step_95
  · exact orbit_gamma47B_step_96
  · exact orbit_gamma47B_step_97
  · exact orbit_gamma47B_step_98
  · exact orbit_gamma47B_step_99
  · exact orbit_gamma47B_step_100
  · exact orbit_gamma47B_step_101
  · exact orbit_gamma47B_step_102
  · exact orbit_gamma47B_step_103
  · exact orbit_gamma47B_step_104
  · exact orbit_gamma47B_step_105
  · exact orbit_gamma47B_step_106
  · exact orbit_gamma47B_step_107
  · exact orbit_gamma47B_step_108
  · exact orbit_gamma47B_step_109
  · exact orbit_gamma47B_step_110
  · exact orbit_gamma47B_step_111
  · exact orbit_gamma47B_step_112
  · exact orbit_gamma47B_step_113
  · exact orbit_gamma47B_step_114
  · exact orbit_gamma47B_step_115
  · exact orbit_gamma47B_step_116
  · exact orbit_gamma47B_step_117
  · exact orbit_gamma47B_step_118
  · exact orbit_gamma47B_step_119
  · exact orbit_gamma47B_step_120
  · exact orbit_gamma47B_step_121
  · exact orbit_gamma47B_step_122
  · exact orbit_gamma47B_step_123
  · exact orbit_gamma47B_step_124
  · exact orbit_gamma47B_step_125
  · exact orbit_gamma47B_step_126
  · exact orbit_gamma47B_step_127
  · exact orbit_gamma47B_step_128
  · exact orbit_gamma47B_step_129
  · exact orbit_gamma47B_step_130
  · exact orbit_gamma47B_step_131
  · exact orbit_gamma47B_step_132
  · exact orbit_gamma47B_step_133
  · exact orbit_gamma47B_step_134
  · exact orbit_gamma47B_step_135
  · exact orbit_gamma47B_step_136
  · exact orbit_gamma47B_step_137
  · exact orbit_gamma47B_step_138
  · exact orbit_gamma47B_step_139
  · exact orbit_gamma47B_step_140
  · exact orbit_gamma47B_step_141

private theorem pivots_block0 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (0+j.val)) = true := by decide +kernel

private theorem pivots_block1 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (8+j.val)) = true := by decide +kernel

private theorem pivots_block2 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (16+j.val)) = true := by decide +kernel

private theorem pivots_block3 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (24+j.val)) = true := by decide +kernel

private theorem pivots_block4 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (32+j.val)) = true := by decide +kernel

private theorem pivots_block5 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (40+j.val)) = true := by decide +kernel

private theorem pivots_block6 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (48+j.val)) = true := by decide +kernel

private theorem pivots_block7 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (56+j.val)) = true := by decide +kernel

private theorem pivots_block8 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (64+j.val)) = true := by decide +kernel

private theorem pivots_block9 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (72+j.val)) = true := by decide +kernel

private theorem pivots_block10 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (80+j.val)) = true := by decide +kernel

private theorem pivots_block11 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (88+j.val)) = true := by decide +kernel

private theorem pivots_block12 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (96+j.val)) = true := by decide +kernel

private theorem pivots_block13 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (104+j.val)) = true := by decide +kernel

private theorem pivots_block14 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (112+j.val)) = true := by decide +kernel

private theorem pivots_block15 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (120+j.val)) = true := by decide +kernel

private theorem pivots_block16 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (128+j.val)) = true := by decide +kernel

private theorem pivots_block17 : ∀ j : Fin 8,
    checkPivot 2 witness_gamma47B (Fin.ofNat 139 (136+j.val)) = true := by decide +kernel

theorem orbit_gamma47B_pivots : ∀ i : Fin 139, checkPivot 2 witness_gamma47B i = true := by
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
    checkCover witness_gamma47B (Fin.ofNat 142 (0+j.val)) = true := by decide +kernel

private theorem cover_block1 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (8+j.val)) = true := by decide +kernel

private theorem cover_block2 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (16+j.val)) = true := by decide +kernel

private theorem cover_block3 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (24+j.val)) = true := by decide +kernel

private theorem cover_block4 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (32+j.val)) = true := by decide +kernel

private theorem cover_block5 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (40+j.val)) = true := by decide +kernel

private theorem cover_block6 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (48+j.val)) = true := by decide +kernel

private theorem cover_block7 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (56+j.val)) = true := by decide +kernel

private theorem cover_block8 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (64+j.val)) = true := by decide +kernel

private theorem cover_block9 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (72+j.val)) = true := by decide +kernel

private theorem cover_block10 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (80+j.val)) = true := by decide +kernel

private theorem cover_block11 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (88+j.val)) = true := by decide +kernel

private theorem cover_block12 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (96+j.val)) = true := by decide +kernel

private theorem cover_block13 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (104+j.val)) = true := by decide +kernel

private theorem cover_block14 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (112+j.val)) = true := by decide +kernel

private theorem cover_block15 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (120+j.val)) = true := by decide +kernel

private theorem cover_block16 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (128+j.val)) = true := by decide +kernel

private theorem cover_block17 : ∀ j : Fin 8,
    checkCover witness_gamma47B (Fin.ofNat 142 (136+j.val)) = true := by decide +kernel

theorem orbit_gamma47B_cover : ∀ i : Fin 142, checkCover witness_gamma47B i = true := by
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
    checkOrder witness_gamma47B (Fin.ofNat 138 (0+j.val)) = true := by decide +kernel

private theorem order_block1 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (8+j.val)) = true := by decide +kernel

private theorem order_block2 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (16+j.val)) = true := by decide +kernel

private theorem order_block3 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (24+j.val)) = true := by decide +kernel

private theorem order_block4 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (32+j.val)) = true := by decide +kernel

private theorem order_block5 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (40+j.val)) = true := by decide +kernel

private theorem order_block6 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (48+j.val)) = true := by decide +kernel

private theorem order_block7 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (56+j.val)) = true := by decide +kernel

private theorem order_block8 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (64+j.val)) = true := by decide +kernel

private theorem order_block9 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (72+j.val)) = true := by decide +kernel

private theorem order_block10 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (80+j.val)) = true := by decide +kernel

private theorem order_block11 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (88+j.val)) = true := by decide +kernel

private theorem order_block12 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (96+j.val)) = true := by decide +kernel

private theorem order_block13 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (104+j.val)) = true := by decide +kernel

private theorem order_block14 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (112+j.val)) = true := by decide +kernel

private theorem order_block15 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (120+j.val)) = true := by decide +kernel

private theorem order_block16 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (128+j.val)) = true := by decide +kernel

private theorem order_block17 : ∀ j : Fin 8,
    checkOrder witness_gamma47B (Fin.ofNat 138 (136+j.val)) = true := by decide +kernel

theorem orbit_gamma47B_order : ∀ i : Fin 138, checkOrder witness_gamma47B i = true := by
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
