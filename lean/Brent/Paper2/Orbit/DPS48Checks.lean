import Brent.Paper2.Orbit.DPS48InverseRank
import Brent.Paper2.Orbit.DPS48Source.B0
import Brent.Paper2.Orbit.DPS48Source.B1
import Brent.Paper2.Orbit.DPS48Source.B2
import Brent.Paper2.Orbit.DPS48Source.B3
import Brent.Paper2.Orbit.DPS48Source.B4
import Brent.Paper2.Orbit.DPS48Source.B5
import Brent.Paper2.Orbit.DPS48Source.B6
import Brent.Paper2.Orbit.DPS48Source.B7
import Brent.Paper2.Orbit.DPS48Source.B8
import Brent.Paper2.Orbit.DPS48Source.B9
import Brent.Paper2.Orbit.DPS48Source.B10
import Brent.Paper2.Orbit.DPS48Source.B11
import Brent.Paper2.Orbit.DPS48Source.B12
import Brent.Paper2.Orbit.DPS48Source.B13
import Brent.Paper2.Orbit.DPS48Source.B14
import Brent.Paper2.Orbit.DPS48Source.B15
import Brent.Paper2.Orbit.DPS48Source.B16
import Brent.Paper2.Orbit.DPS48Source.B17

import Brent.Paper2.Rank.CheckBlocks

namespace Brent.Paper2.Orbit.DPS48
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def cachedTrace : Trace 141 2304 141 := traceOfRaw DPS48KernelTraceData.orbitRaw

theorem packed_original (i : Fin 141) : pack 3 (original i) = packedSource i := by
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

/-- Compose exact eight-row generator checkpoints, without regeneration. -/
theorem prefix_replay : runRows 3 2304 sourceNat (List.range 141) (state 0) = state 141 := by
  rw [show List.range 141 = List.range' 0 8 ++ List.range' 8 8 ++ List.range' 16 8 ++ List.range' 24 8 ++ List.range' 32 8 ++ List.range' 40 8 ++ List.range' 48 8 ++ List.range' 56 8 ++ List.range' 64 8 ++ List.range' 72 8 ++ List.range' 80 8 ++ List.range' 88 8 ++ List.range' 96 8 ++ List.range' 104 8 ++ List.range' 112 8 ++ List.range' 120 8 ++ List.range' 128 8 ++ List.range' 136 5 from by decide]
  rw [runRows_append, checkpoint_0]
  rw [runRows_append, checkpoint_1]
  rw [runRows_append, checkpoint_2]
  rw [runRows_append, checkpoint_3]
  rw [runRows_append, checkpoint_4]
  rw [runRows_append, checkpoint_5]
  rw [runRows_append, checkpoint_6]
  rw [runRows_append, checkpoint_7]
  rw [runRows_append, checkpoint_8]
  rw [runRows_append, checkpoint_9]
  rw [runRows_append, checkpoint_10]
  rw [runRows_append, checkpoint_11]
  rw [runRows_append, checkpoint_12]
  rw [runRows_append, checkpoint_13]
  rw [runRows_append, checkpoint_14]
  rw [runRows_append, checkpoint_15]
  rw [runRows_append, checkpoint_16]
  exact checkpoint_17

private theorem raw_binding : buildRaw 3 2304 original = DPS48KernelTraceData.orbitRaw := by
  rw [buildRaw_eq_runRows, ← state_zero]
  calc
    _ = runRows 3 2304 sourceNat (List.range 141) (state 0) := by
      apply runRows_congr
      intro i hi
      exact packed_original (Fin.ofNat 141 i)
    _ = state 141 := prefix_replay
    _ = DPS48KernelTraceData.orbitRaw := state_orbit

theorem trace_eq_cached : trace = cachedTrace := by
  unfold trace build cachedTrace
  rw [raw_binding]

theorem cached_eq_bounded : cachedTrace = boundedTrace := rawTrace_eq_bounded

theorem steps : ∀ i : Fin 141, checkStep 3 original trace i=true := by
  rw [trace_eq_cached, cached_eq_bounded]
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

private theorem pivots_0 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (0+j.val)) = true := by
  decide +kernel

private theorem pivots_1 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (8+j.val)) = true := by
  decide +kernel

private theorem pivots_2 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (16+j.val)) = true := by
  decide +kernel

private theorem pivots_3 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (24+j.val)) = true := by
  decide +kernel

private theorem pivots_4 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (32+j.val)) = true := by
  decide +kernel

private theorem pivots_5 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (40+j.val)) = true := by
  decide +kernel

private theorem pivots_6 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (48+j.val)) = true := by
  decide +kernel

private theorem pivots_7 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (56+j.val)) = true := by
  decide +kernel

private theorem pivots_8 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (64+j.val)) = true := by
  decide +kernel

private theorem pivots_9 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (72+j.val)) = true := by
  decide +kernel

private theorem pivots_10 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (80+j.val)) = true := by
  decide +kernel

private theorem pivots_11 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (88+j.val)) = true := by
  decide +kernel

private theorem pivots_12 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (96+j.val)) = true := by
  decide +kernel

private theorem pivots_13 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (104+j.val)) = true := by
  decide +kernel

private theorem pivots_14 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (112+j.val)) = true := by
  decide +kernel

private theorem pivots_15 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (120+j.val)) = true := by
  decide +kernel

private theorem pivots_16 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (128+j.val)) = true := by
  decide +kernel

private theorem pivots_17 : ∀ j : Fin 8, checkPivot 3 boundedTrace (Fin.ofNat 141 (136+j.val)) = true := by
  decide +kernel

theorem pivots : ∀ i : Fin 141, checkPivot 3 trace i=true := by
  rw [trace_eq_cached, cached_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 18 (by decide)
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

private theorem cover_0 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (0+j.val)) = true := by
  decide +kernel

private theorem cover_1 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (8+j.val)) = true := by
  decide +kernel

private theorem cover_2 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (16+j.val)) = true := by
  decide +kernel

private theorem cover_3 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (24+j.val)) = true := by
  decide +kernel

private theorem cover_4 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (32+j.val)) = true := by
  decide +kernel

private theorem cover_5 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (40+j.val)) = true := by
  decide +kernel

private theorem cover_6 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (48+j.val)) = true := by
  decide +kernel

private theorem cover_7 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (56+j.val)) = true := by
  decide +kernel

private theorem cover_8 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (64+j.val)) = true := by
  decide +kernel

private theorem cover_9 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (72+j.val)) = true := by
  decide +kernel

private theorem cover_10 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (80+j.val)) = true := by
  decide +kernel

private theorem cover_11 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (88+j.val)) = true := by
  decide +kernel

private theorem cover_12 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (96+j.val)) = true := by
  decide +kernel

private theorem cover_13 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (104+j.val)) = true := by
  decide +kernel

private theorem cover_14 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (112+j.val)) = true := by
  decide +kernel

private theorem cover_15 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (120+j.val)) = true := by
  decide +kernel

private theorem cover_16 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (128+j.val)) = true := by
  decide +kernel

private theorem cover_17 : ∀ j : Fin 8, checkCover boundedTrace (Fin.ofNat 141 (136+j.val)) = true := by
  decide +kernel

theorem cover : ∀ i : Fin 141, checkCover trace i=true := by
  rw [trace_eq_cached, cached_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 18 (by decide)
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

private theorem order_0 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (0+j.val)) = true := by
  decide +kernel

private theorem order_1 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (8+j.val)) = true := by
  decide +kernel

private theorem order_2 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (16+j.val)) = true := by
  decide +kernel

private theorem order_3 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (24+j.val)) = true := by
  decide +kernel

private theorem order_4 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (32+j.val)) = true := by
  decide +kernel

private theorem order_5 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (40+j.val)) = true := by
  decide +kernel

private theorem order_6 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (48+j.val)) = true := by
  decide +kernel

private theorem order_7 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (56+j.val)) = true := by
  decide +kernel

private theorem order_8 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (64+j.val)) = true := by
  decide +kernel

private theorem order_9 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (72+j.val)) = true := by
  decide +kernel

private theorem order_10 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (80+j.val)) = true := by
  decide +kernel

private theorem order_11 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (88+j.val)) = true := by
  decide +kernel

private theorem order_12 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (96+j.val)) = true := by
  decide +kernel

private theorem order_13 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (104+j.val)) = true := by
  decide +kernel

private theorem order_14 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (112+j.val)) = true := by
  decide +kernel

private theorem order_15 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (120+j.val)) = true := by
  decide +kernel

private theorem order_16 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (128+j.val)) = true := by
  decide +kernel

private theorem order_17 : ∀ j : Fin 8, checkOrder boundedTrace (Fin.ofNat 140 (136+j.val)) = true := by
  decide +kernel

theorem order : ∀ i : Fin 140, checkOrder trace i=true := by
  rw [trace_eq_cached, cached_eq_bounded]
  apply RankWitness.all_of_blocks8 _ 18 (by decide)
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

theorem rank_mod3_trace :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
      (Set.range (fun i : Fin 141 => fun x : V48 => (rowInt i x : ZMod 3))))=141 := by
  have h := rank_of_checks (p:=3) (by decide) (variableNumber 48)
    original trace steps pivots cover (order_of_checks _ order)
  have he : (fun i : Fin 141 => SparseRow.decode (K:=ZMod 3)
      (fun x : V48 => (variableNumber 48 x).val) (original i)) =
      fun i x => (rowInt i x : ZMod 3) := by
    funext i x
    rw [SparseRow.decode,original_entry]
  rw [he] at h
  exact h

end Brent.Paper2.Orbit.DPS48
