import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C5

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_48_data : Array Row := #[(⟨4294967297, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_48_0 : sourceChunk .c5 48 0 =
    source_48_data.getD 0 zero := by decide +kernel

private theorem source_48_1 : sourceChunk .c5 48 1 =
    source_48_data.getD 1 zero := by decide +kernel

private theorem source_48_2 : sourceChunk .c5 48 2 =
    source_48_data.getD 2 zero := by decide +kernel

private theorem source_48_3 : sourceChunk .c5 48 3 =
    source_48_data.getD 3 zero := by decide +kernel

private theorem source_48_4 : sourceChunk .c5 48 4 =
    source_48_data.getD 4 zero := by decide +kernel

private theorem source_48_5 : sourceChunk .c5 48 5 =
    source_48_data.getD 5 zero := by decide +kernel

private theorem source_48_chunks (b : Fin 6) : sourceChunk .c5 48 b =
    source_48_data.getD b.val zero := by
  fin_cases b
  · exact source_48_0
  · exact source_48_1
  · exact source_48_2
  · exact source_48_3
  · exact source_48_4
  · exact source_48_5

private theorem source_48 : pack 2 (original .c5 48) = (⟨4294967297, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 48 =
    (fun b => source_48_data.getD b.val zero) from funext source_48_chunks]
  decide +kernel

theorem orbit_c5_step_48 : checkStep 2 (original .c5) witness_c5 48 = true := by
  unfold checkStep
  rw [source_48]
  decide +kernel

private def source_49_data : Array Row := #[(⟨4295032832, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_49_0 : sourceChunk .c5 49 0 =
    source_49_data.getD 0 zero := by decide +kernel

private theorem source_49_1 : sourceChunk .c5 49 1 =
    source_49_data.getD 1 zero := by decide +kernel

private theorem source_49_2 : sourceChunk .c5 49 2 =
    source_49_data.getD 2 zero := by decide +kernel

private theorem source_49_3 : sourceChunk .c5 49 3 =
    source_49_data.getD 3 zero := by decide +kernel

private theorem source_49_4 : sourceChunk .c5 49 4 =
    source_49_data.getD 4 zero := by decide +kernel

private theorem source_49_5 : sourceChunk .c5 49 5 =
    source_49_data.getD 5 zero := by decide +kernel

private theorem source_49_chunks (b : Fin 6) : sourceChunk .c5 49 b =
    source_49_data.getD b.val zero := by
  fin_cases b
  · exact source_49_0
  · exact source_49_1
  · exact source_49_2
  · exact source_49_3
  · exact source_49_4
  · exact source_49_5

private theorem source_49 : pack 2 (original .c5 49) = (⟨4295032832, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 49 =
    (fun b => source_49_data.getD b.val zero) from funext source_49_chunks]
  decide +kernel

theorem orbit_c5_step_49 : checkStep 2 (original .c5) witness_c5 49 = true := by
  unfold checkStep
  rw [source_49]
  decide +kernel

private def source_50_data : Array Row := #[(⟨5611833656956951638199762944, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_50_0 : sourceChunk .c5 50 0 =
    source_50_data.getD 0 zero := by decide +kernel

private theorem source_50_1 : sourceChunk .c5 50 1 =
    source_50_data.getD 1 zero := by decide +kernel

private theorem source_50_2 : sourceChunk .c5 50 2 =
    source_50_data.getD 2 zero := by decide +kernel

private theorem source_50_3 : sourceChunk .c5 50 3 =
    source_50_data.getD 3 zero := by decide +kernel

private theorem source_50_4 : sourceChunk .c5 50 4 =
    source_50_data.getD 4 zero := by decide +kernel

private theorem source_50_5 : sourceChunk .c5 50 5 =
    source_50_data.getD 5 zero := by decide +kernel

private theorem source_50_chunks (b : Fin 6) : sourceChunk .c5 50 b =
    source_50_data.getD b.val zero := by
  fin_cases b
  · exact source_50_0
  · exact source_50_1
  · exact source_50_2
  · exact source_50_3
  · exact source_50_4
  · exact source_50_5

private theorem source_50 : pack 2 (original .c5 50) = (⟨5611833656956951638199762944, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 50 =
    (fun b => source_50_data.getD b.val zero) from funext source_50_chunks]
  decide +kernel

theorem orbit_c5_step_50 : checkStep 2 (original .c5) witness_c5 50 = true := by
  unfold checkStep
  rw [source_50]
  decide +kernel

private def source_51_data : Array Row := #[(⟨5611994547152919523695263744, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_51_0 : sourceChunk .c5 51 0 =
    source_51_data.getD 0 zero := by decide +kernel

private theorem source_51_1 : sourceChunk .c5 51 1 =
    source_51_data.getD 1 zero := by decide +kernel

private theorem source_51_2 : sourceChunk .c5 51 2 =
    source_51_data.getD 2 zero := by decide +kernel

private theorem source_51_3 : sourceChunk .c5 51 3 =
    source_51_data.getD 3 zero := by decide +kernel

private theorem source_51_4 : sourceChunk .c5 51 4 =
    source_51_data.getD 4 zero := by decide +kernel

private theorem source_51_5 : sourceChunk .c5 51 5 =
    source_51_data.getD 5 zero := by decide +kernel

private theorem source_51_chunks (b : Fin 6) : sourceChunk .c5 51 b =
    source_51_data.getD b.val zero := by
  fin_cases b
  · exact source_51_0
  · exact source_51_1
  · exact source_51_2
  · exact source_51_3
  · exact source_51_4
  · exact source_51_5

private theorem source_51 : pack 2 (original .c5 51) = (⟨5611994547152919523695263744, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 51 =
    (fun b => source_51_data.getD b.val zero) from funext source_51_chunks]
  decide +kernel

theorem orbit_c5_step_51 : checkStep 2 (original .c5) witness_c5 51 = true := by
  unfold checkStep
  rw [source_51]
  decide +kernel

private def source_52_data : Array Row := #[(⟨11196651004249485461553931987374883425222656, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_52_0 : sourceChunk .c5 52 0 =
    source_52_data.getD 0 zero := by decide +kernel

private theorem source_52_1 : sourceChunk .c5 52 1 =
    source_52_data.getD 1 zero := by decide +kernel

private theorem source_52_2 : sourceChunk .c5 52 2 =
    source_52_data.getD 2 zero := by decide +kernel

private theorem source_52_3 : sourceChunk .c5 52 3 =
    source_52_data.getD 3 zero := by decide +kernel

private theorem source_52_4 : sourceChunk .c5 52 4 =
    source_52_data.getD 4 zero := by decide +kernel

private theorem source_52_5 : sourceChunk .c5 52 5 =
    source_52_data.getD 5 zero := by decide +kernel

private theorem source_52_chunks (b : Fin 6) : sourceChunk .c5 52 b =
    source_52_data.getD b.val zero := by
  fin_cases b
  · exact source_52_0
  · exact source_52_1
  · exact source_52_2
  · exact source_52_3
  · exact source_52_4
  · exact source_52_5

private theorem source_52 : pack 2 (original .c5 52) = (⟨11196651004249485461553931987374883425222656, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 52 =
    (fun b => source_52_data.getD b.val zero) from funext source_52_chunks]
  decide +kernel

theorem orbit_c5_step_52 : checkStep 2 (original .c5) witness_c5 52 = true := by
  unfold checkStep
  rw [source_52]
  decide +kernel

private def source_53_data : Array Row := #[(⟨11196888278748400526351846669556153929695232, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_53_0 : sourceChunk .c5 53 0 =
    source_53_data.getD 0 zero := by decide +kernel

private theorem source_53_1 : sourceChunk .c5 53 1 =
    source_53_data.getD 1 zero := by decide +kernel

private theorem source_53_2 : sourceChunk .c5 53 2 =
    source_53_data.getD 2 zero := by decide +kernel

private theorem source_53_3 : sourceChunk .c5 53 3 =
    source_53_data.getD 3 zero := by decide +kernel

private theorem source_53_4 : sourceChunk .c5 53 4 =
    source_53_data.getD 4 zero := by decide +kernel

private theorem source_53_5 : sourceChunk .c5 53 5 =
    source_53_data.getD 5 zero := by decide +kernel

private theorem source_53_chunks (b : Fin 6) : sourceChunk .c5 53 b =
    source_53_data.getD b.val zero := by
  fin_cases b
  · exact source_53_0
  · exact source_53_1
  · exact source_53_2
  · exact source_53_3
  · exact source_53_4
  · exact source_53_5

private theorem source_53 : pack 2 (original .c5 53) = (⟨11196888278748400526351846669556153929695232, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 53 =
    (fun b => source_53_data.getD b.val zero) from funext source_53_chunks]
  decide +kernel

theorem orbit_c5_step_53 : checkStep 2 (original .c5) witness_c5 53 = true := by
  unfold checkStep
  rw [source_53]
  decide +kernel

private def source_54_data : Array Row := #[(⟨3176097008490226585114264929962880934072220675089763401728, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_54_0 : sourceChunk .c5 54 0 =
    source_54_data.getD 0 zero := by decide +kernel

private theorem source_54_1 : sourceChunk .c5 54 1 =
    source_54_data.getD 1 zero := by decide +kernel

private theorem source_54_2 : sourceChunk .c5 54 2 =
    source_54_data.getD 2 zero := by decide +kernel

private theorem source_54_3 : sourceChunk .c5 54 3 =
    source_54_data.getD 3 zero := by decide +kernel

private theorem source_54_4 : sourceChunk .c5 54 4 =
    source_54_data.getD 4 zero := by decide +kernel

private theorem source_54_5 : sourceChunk .c5 54 5 =
    source_54_data.getD 5 zero := by decide +kernel

private theorem source_54_chunks (b : Fin 6) : sourceChunk .c5 54 b =
    source_54_data.getD b.val zero := by
  fin_cases b
  · exact source_54_0
  · exact source_54_1
  · exact source_54_2
  · exact source_54_3
  · exact source_54_4
  · exact source_54_5

private theorem source_54 : pack 2 (original .c5 54) = (⟨3176097008490226585114264929962880934072220675089763401728, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 54 =
    (fun b => source_54_data.getD b.val zero) from funext source_54_chunks]
  decide +kernel

theorem orbit_c5_step_54 : checkStep 2 (original .c5) witness_c5 54 = true := by
  unfold checkStep
  rw [source_54]
  decide +kernel

private def source_55_data : Array Row := #[(⟨3176106186674837097018000532909765241307200269981885399040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_55_0 : sourceChunk .c5 55 0 =
    source_55_data.getD 0 zero := by decide +kernel

private theorem source_55_1 : sourceChunk .c5 55 1 =
    source_55_data.getD 1 zero := by decide +kernel

private theorem source_55_2 : sourceChunk .c5 55 2 =
    source_55_data.getD 2 zero := by decide +kernel

private theorem source_55_3 : sourceChunk .c5 55 3 =
    source_55_data.getD 3 zero := by decide +kernel

private theorem source_55_4 : sourceChunk .c5 55 4 =
    source_55_data.getD 4 zero := by decide +kernel

private theorem source_55_5 : sourceChunk .c5 55 5 =
    source_55_data.getD 5 zero := by decide +kernel

private theorem source_55_chunks (b : Fin 6) : sourceChunk .c5 55 b =
    source_55_data.getD b.val zero := by
  fin_cases b
  · exact source_55_0
  · exact source_55_1
  · exact source_55_2
  · exact source_55_3
  · exact source_55_4
  · exact source_55_5

private theorem source_55 : pack 2 (original .c5 55) = (⟨3176106186674837097018000532909765241307200269981885399040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 55 =
    (fun b => source_55_data.getD b.val zero) from funext source_55_chunks]
  decide +kernel

theorem orbit_c5_step_55 : checkStep 2 (original .c5) witness_c5 55 = true := by
  unfold checkStep
  rw [source_55]
  decide +kernel

private def source_56_data : Array Row := #[(⟨443545042571477502873678273439395005919674593232654817508016455147323392, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_56_0 : sourceChunk .c5 56 0 =
    source_56_data.getD 0 zero := by decide +kernel

private theorem source_56_1 : sourceChunk .c5 56 1 =
    source_56_data.getD 1 zero := by decide +kernel

private theorem source_56_2 : sourceChunk .c5 56 2 =
    source_56_data.getD 2 zero := by decide +kernel

private theorem source_56_3 : sourceChunk .c5 56 3 =
    source_56_data.getD 3 zero := by decide +kernel

private theorem source_56_4 : sourceChunk .c5 56 4 =
    source_56_data.getD 4 zero := by decide +kernel

private theorem source_56_5 : sourceChunk .c5 56 5 =
    source_56_data.getD 5 zero := by decide +kernel

private theorem source_56_chunks (b : Fin 6) : sourceChunk .c5 56 b =
    source_56_data.getD b.val zero := by
  fin_cases b
  · exact source_56_0
  · exact source_56_1
  · exact source_56_2
  · exact source_56_3
  · exact source_56_4
  · exact source_56_5

private theorem source_56 : pack 2 (original .c5 56) = (⟨443545042571477502873678273439395005919674593232654817508016455147323392, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 56 =
    (fun b => source_56_data.getD b.val zero) from funext source_56_chunks]
  decide +kernel

theorem orbit_c5_step_56 : checkStep 2 (original .c5) witness_c5 56 = true := by
  unfold checkStep
  rw [source_56]
  decide +kernel

private def source_57_data : Array Row := #[(⟨443552040076092334330555996218095788975700739123906105257485485779976192, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_57_0 : sourceChunk .c5 57 0 =
    source_57_data.getD 0 zero := by decide +kernel

private theorem source_57_1 : sourceChunk .c5 57 1 =
    source_57_data.getD 1 zero := by decide +kernel

private theorem source_57_2 : sourceChunk .c5 57 2 =
    source_57_data.getD 2 zero := by decide +kernel

private theorem source_57_3 : sourceChunk .c5 57 3 =
    source_57_data.getD 3 zero := by decide +kernel

private theorem source_57_4 : sourceChunk .c5 57 4 =
    source_57_data.getD 4 zero := by decide +kernel

private theorem source_57_5 : sourceChunk .c5 57 5 =
    source_57_data.getD 5 zero := by decide +kernel

private theorem source_57_chunks (b : Fin 6) : sourceChunk .c5 57 b =
    source_57_data.getD b.val zero := by
  fin_cases b
  · exact source_57_0
  · exact source_57_1
  · exact source_57_2
  · exact source_57_3
  · exact source_57_4
  · exact source_57_5

private theorem source_57 : pack 2 (original .c5 57) = (⟨443552040076092334330555996218095788975700739123906105257485485779976192, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 57 =
    (fun b => source_57_data.getD b.val zero) from funext source_57_chunks]
  decide +kernel

theorem orbit_c5_step_57 : checkStep 2 (original .c5) witness_c5 57 = true := by
  unfold checkStep
  rw [source_57]
  decide +kernel

private def source_58_data : Array Row := #[(⟨129202658520769916829623543943843467514775850527090884731142046147074784843951566225408, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_58_0 : sourceChunk .c5 58 0 =
    source_58_data.getD 0 zero := by decide +kernel

private theorem source_58_1 : sourceChunk .c5 58 1 =
    source_58_data.getD 1 zero := by decide +kernel

private theorem source_58_2 : sourceChunk .c5 58 2 =
    source_58_data.getD 2 zero := by decide +kernel

private theorem source_58_3 : sourceChunk .c5 58 3 =
    source_58_data.getD 3 zero := by decide +kernel

private theorem source_58_4 : sourceChunk .c5 58 4 =
    source_58_data.getD 4 zero := by decide +kernel

private theorem source_58_5 : sourceChunk .c5 58 5 =
    source_58_data.getD 5 zero := by decide +kernel

private theorem source_58_chunks (b : Fin 6) : sourceChunk .c5 58 b =
    source_58_data.getD b.val zero := by
  fin_cases b
  · exact source_58_0
  · exact source_58_1
  · exact source_58_2
  · exact source_58_3
  · exact source_58_4
  · exact source_58_5

private theorem source_58 : pack 2 (original .c5 58) = (⟨129202658520769916829623543943843467514775850527090884731142046147074784843951566225408, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 58 =
    (fun b => source_58_data.getD b.val zero) from funext source_58_chunks]
  decide +kernel

theorem orbit_c5_step_58 : checkStep 2 (original .c5) witness_c5 58 = true := by
  unfold checkStep
  rw [source_58]
  decide +kernel

private def source_59_data : Array Row := #[(⟨129202717719281186230402831968255390481387019474629521811224093234371232207396906467328, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_59_0 : sourceChunk .c5 59 0 =
    source_59_data.getD 0 zero := by decide +kernel

private theorem source_59_1 : sourceChunk .c5 59 1 =
    source_59_data.getD 1 zero := by decide +kernel

private theorem source_59_2 : sourceChunk .c5 59 2 =
    source_59_data.getD 2 zero := by decide +kernel

private theorem source_59_3 : sourceChunk .c5 59 3 =
    source_59_data.getD 3 zero := by decide +kernel

private theorem source_59_4 : sourceChunk .c5 59 4 =
    source_59_data.getD 4 zero := by decide +kernel

private theorem source_59_5 : sourceChunk .c5 59 5 =
    source_59_data.getD 5 zero := by decide +kernel

private theorem source_59_chunks (b : Fin 6) : sourceChunk .c5 59 b =
    source_59_data.getD b.val zero := by
  fin_cases b
  · exact source_59_0
  · exact source_59_1
  · exact source_59_2
  · exact source_59_3
  · exact source_59_4
  · exact source_59_5

private theorem source_59 : pack 2 (original .c5 59) = (⟨129202717719281186230402831968255390481387019474629521811224093234371232207396906467328, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 59 =
    (fun b => source_59_data.getD b.val zero) from funext source_59_chunks]
  decide +kernel

theorem orbit_c5_step_59 : checkStep 2 (original .c5) witness_c5 59 = true := by
  unfold checkStep
  rw [source_59]
  decide +kernel

private def source_60_data : Array Row := #[(⟨36363043318518304812965157976018989371693878805477684452941903224095835312869676466451756713624207360, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_60_0 : sourceChunk .c5 60 0 =
    source_60_data.getD 0 zero := by decide +kernel

private theorem source_60_1 : sourceChunk .c5 60 1 =
    source_60_data.getD 1 zero := by decide +kernel

private theorem source_60_2 : sourceChunk .c5 60 2 =
    source_60_data.getD 2 zero := by decide +kernel

private theorem source_60_3 : sourceChunk .c5 60 3 =
    source_60_data.getD 3 zero := by decide +kernel

private theorem source_60_4 : sourceChunk .c5 60 4 =
    source_60_data.getD 4 zero := by decide +kernel

private theorem source_60_5 : sourceChunk .c5 60 5 =
    source_60_data.getD 5 zero := by decide +kernel

private theorem source_60_chunks (b : Fin 6) : sourceChunk .c5 60 b =
    source_60_data.getD b.val zero := by
  fin_cases b
  · exact source_60_0
  · exact source_60_1
  · exact source_60_2
  · exact source_60_3
  · exact source_60_4
  · exact source_60_5

private theorem source_60 : pack 2 (original .c5 60) = (⟨36363043318518304812965157976018989371693878805477684452941903224095835312869676466451756713624207360, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 60 =
    (fun b => source_60_data.getD b.val zero) from funext source_60_chunks]
  decide +kernel

theorem orbit_c5_step_60 : checkStep 2 (original .c5) witness_c5 60 = true := by
  unfold checkStep
  rw [source_60]
  decide +kernel

private def source_61_data : Array Row := #[(⟨36363598155524951135350971670140846899057461631766597057958129606045625555485579460296283626519134208, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_61_0 : sourceChunk .c5 61 0 =
    source_61_data.getD 0 zero := by decide +kernel

private theorem source_61_1 : sourceChunk .c5 61 1 =
    source_61_data.getD 1 zero := by decide +kernel

private theorem source_61_2 : sourceChunk .c5 61 2 =
    source_61_data.getD 2 zero := by decide +kernel

private theorem source_61_3 : sourceChunk .c5 61 3 =
    source_61_data.getD 3 zero := by decide +kernel

private theorem source_61_4 : sourceChunk .c5 61 4 =
    source_61_data.getD 4 zero := by decide +kernel

private theorem source_61_5 : sourceChunk .c5 61 5 =
    source_61_data.getD 5 zero := by decide +kernel

private theorem source_61_chunks (b : Fin 6) : sourceChunk .c5 61 b =
    source_61_data.getD b.val zero := by
  fin_cases b
  · exact source_61_0
  · exact source_61_1
  · exact source_61_2
  · exact source_61_3
  · exact source_61_4
  · exact source_61_5

private theorem source_61 : pack 2 (original .c5 61) = (⟨36363598155524951135350971670140846899057461631766597057958129606045625555485579460296283626519134208, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 61 =
    (fun b => source_61_data.getD b.val zero) from funext source_61_chunks]
  decide +kernel

theorem orbit_c5_step_61 : checkStep 2 (original .c5) witness_c5 61 = true := by
  unfold checkStep
  rw [source_61]
  decide +kernel

private def source_62_data : Array Row := #[(⟨4809820550892068405622360152244880960198417878140941469116175858378221925647619881051230104825913226603947622400, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_62_0 : sourceChunk .c5 62 0 =
    source_62_data.getD 0 zero := by decide +kernel

private theorem source_62_1 : sourceChunk .c5 62 1 =
    source_62_data.getD 1 zero := by decide +kernel

private theorem source_62_2 : sourceChunk .c5 62 2 =
    source_62_data.getD 2 zero := by decide +kernel

private theorem source_62_3 : sourceChunk .c5 62 3 =
    source_62_data.getD 3 zero := by decide +kernel

private theorem source_62_4 : sourceChunk .c5 62 4 =
    source_62_data.getD 4 zero := by decide +kernel

private theorem source_62_5 : sourceChunk .c5 62 5 =
    source_62_data.getD 5 zero := by decide +kernel

private theorem source_62_chunks (b : Fin 6) : sourceChunk .c5 62 b =
    source_62_data.getD b.val zero := by
  fin_cases b
  · exact source_62_0
  · exact source_62_1
  · exact source_62_2
  · exact source_62_3
  · exact source_62_4
  · exact source_62_5

private theorem source_62 : pack 2 (original .c5 62) = (⟨4809820550892068405622360152244880960198417878140941469116175858378221925647619881051230104825913226603947622400, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 62 =
    (fun b => source_62_data.getD b.val zero) from funext source_62_chunks]
  decide +kernel

theorem orbit_c5_step_62 : checkStep 2 (original .c5) witness_c5 62 = true := by
  unfold checkStep
  rw [source_62]
  decide +kernel

private def source_63_data : Array Row := #[(⟨4809888601476522133006027808493211898847503350243892480204491512540824464966752923727513789285705827831372578816, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_63_0 : sourceChunk .c5 63 0 =
    source_63_data.getD 0 zero := by decide +kernel

private theorem source_63_1 : sourceChunk .c5 63 1 =
    source_63_data.getD 1 zero := by decide +kernel

private theorem source_63_2 : sourceChunk .c5 63 2 =
    source_63_data.getD 2 zero := by decide +kernel

private theorem source_63_3 : sourceChunk .c5 63 3 =
    source_63_data.getD 3 zero := by decide +kernel

private theorem source_63_4 : sourceChunk .c5 63 4 =
    source_63_data.getD 4 zero := by decide +kernel

private theorem source_63_5 : sourceChunk .c5 63 5 =
    source_63_data.getD 5 zero := by decide +kernel

private theorem source_63_chunks (b : Fin 6) : sourceChunk .c5 63 b =
    source_63_data.getD b.val zero := by
  fin_cases b
  · exact source_63_0
  · exact source_63_1
  · exact source_63_2
  · exact source_63_3
  · exact source_63_4
  · exact source_63_5

private theorem source_63 : pack 2 (original .c5 63) = (⟨4809888601476522133006027808493211898847503350243892480204491512540824464966752923727513789285705827831372578816, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 63 =
    (fun b => source_63_data.getD b.val zero) from funext source_63_chunks]
  decide +kernel

theorem orbit_c5_step_63 : checkStep 2 (original .c5) witness_c5 63 = true := by
  unfold checkStep
  rw [source_63]
  decide +kernel

private def source_64_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨369599037070500190121523737188051383781157166116990001300425929975740030195983048067973316553708173745714786887246936542122344448, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_64_0 : sourceChunk .c5 64 0 =
    source_64_data.getD 0 zero := by decide +kernel

private theorem source_64_1 : sourceChunk .c5 64 1 =
    source_64_data.getD 1 zero := by decide +kernel

private theorem source_64_2 : sourceChunk .c5 64 2 =
    source_64_data.getD 2 zero := by decide +kernel

private theorem source_64_3 : sourceChunk .c5 64 3 =
    source_64_data.getD 3 zero := by decide +kernel

private theorem source_64_4 : sourceChunk .c5 64 4 =
    source_64_data.getD 4 zero := by decide +kernel

private theorem source_64_5 : sourceChunk .c5 64 5 =
    source_64_data.getD 5 zero := by decide +kernel

private theorem source_64_chunks (b : Fin 6) : sourceChunk .c5 64 b =
    source_64_data.getD b.val zero := by
  fin_cases b
  · exact source_64_0
  · exact source_64_1
  · exact source_64_2
  · exact source_64_3
  · exact source_64_4
  · exact source_64_5

private theorem source_64 : pack 2 (original .c5 64) = (⟨369599037070500190121523737188051383781157166116990001300425929975740030195983048067973316553708173745714786887246936542122344448, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 64 =
    (fun b => source_64_data.getD b.val zero) from funext source_64_chunks]
  decide +kernel

theorem orbit_c5_step_64 : checkStep 2 (original .c5) witness_c5 64 = true := by
  unfold checkStep
  rw [source_64]
  decide +kernel

private def source_65_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨369650278541083909282464788442403647219854570545814389938312891637372568114797920892912818996077065674554651070583286922601299968, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_65_0 : sourceChunk .c5 65 0 =
    source_65_data.getD 0 zero := by decide +kernel

private theorem source_65_1 : sourceChunk .c5 65 1 =
    source_65_data.getD 1 zero := by decide +kernel

private theorem source_65_2 : sourceChunk .c5 65 2 =
    source_65_data.getD 2 zero := by decide +kernel

private theorem source_65_3 : sourceChunk .c5 65 3 =
    source_65_data.getD 3 zero := by decide +kernel

private theorem source_65_4 : sourceChunk .c5 65 4 =
    source_65_data.getD 4 zero := by decide +kernel

private theorem source_65_5 : sourceChunk .c5 65 5 =
    source_65_data.getD 5 zero := by decide +kernel

private theorem source_65_chunks (b : Fin 6) : sourceChunk .c5 65 b =
    source_65_data.getD b.val zero := by
  fin_cases b
  · exact source_65_0
  · exact source_65_1
  · exact source_65_2
  · exact source_65_3
  · exact source_65_4
  · exact source_65_5

private theorem source_65 : pack 2 (original .c5 65) = (⟨369650278541083909282464788442403647219854570545814389938312891637372568114797920892912818996077065674554651070583286922601299968, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 65 =
    (fun b => source_65_data.getD b.val zero) from funext source_65_chunks]
  decide +kernel

theorem orbit_c5_step_65 : checkStep 2 (original .c5) witness_c5 65 = true := by
  unfold checkStep
  rw [source_65]
  decide +kernel

private def source_66_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨95268614772006250449469211002644214787118808362272689202317103465474972906249485034670031419054404397762833591879249785720577869517097533440, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_66_0 : sourceChunk .c5 66 0 =
    source_66_data.getD 0 zero := by decide +kernel

private theorem source_66_1 : sourceChunk .c5 66 1 =
    source_66_data.getD 1 zero := by decide +kernel

private theorem source_66_2 : sourceChunk .c5 66 2 =
    source_66_data.getD 2 zero := by decide +kernel

private theorem source_66_3 : sourceChunk .c5 66 3 =
    source_66_data.getD 3 zero := by decide +kernel

private theorem source_66_4 : sourceChunk .c5 66 4 =
    source_66_data.getD 4 zero := by decide +kernel

private theorem source_66_5 : sourceChunk .c5 66 5 =
    source_66_data.getD 5 zero := by decide +kernel

private theorem source_66_chunks (b : Fin 6) : sourceChunk .c5 66 b =
    source_66_data.getD b.val zero := by
  fin_cases b
  · exact source_66_0
  · exact source_66_1
  · exact source_66_2
  · exact source_66_3
  · exact source_66_4
  · exact source_66_5

private theorem source_66 : pack 2 (original .c5 66) = (⟨95268614772006250449469211002644214787118808362272689202317103465474972906249485034670031419054404397762833591879249785720577869517097533440, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 66 =
    (fun b => source_66_data.getD b.val zero) from funext source_66_chunks]
  decide +kernel

theorem orbit_c5_step_66 : checkStep 2 (original .c5) witness_c5 66 = true := by
  unfold checkStep
  rw [source_66]
  decide +kernel

private def source_67_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨95269658948322377571862068795112306335869187710729527433336046367403114050175519402057165781255845592311386757019733006460114373869037420544, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_67_0 : sourceChunk .c5 67 0 =
    source_67_data.getD 0 zero := by decide +kernel

private theorem source_67_1 : sourceChunk .c5 67 1 =
    source_67_data.getD 1 zero := by decide +kernel

private theorem source_67_2 : sourceChunk .c5 67 2 =
    source_67_data.getD 2 zero := by decide +kernel

private theorem source_67_3 : sourceChunk .c5 67 3 =
    source_67_data.getD 3 zero := by decide +kernel

private theorem source_67_4 : sourceChunk .c5 67 4 =
    source_67_data.getD 4 zero := by decide +kernel

private theorem source_67_5 : sourceChunk .c5 67 5 =
    source_67_data.getD 5 zero := by decide +kernel

private theorem source_67_chunks (b : Fin 6) : sourceChunk .c5 67 b =
    source_67_data.getD b.val zero := by
  fin_cases b
  · exact source_67_0
  · exact source_67_1
  · exact source_67_2
  · exact source_67_3
  · exact source_67_4
  · exact source_67_5

private theorem source_67 : pack 2 (original .c5 67) = (⟨95269658948322377571862068795112306335869187710729527433336046367403114050175519402057165781255845592311386757019733006460114373869037420544, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 67 =
    (fun b => source_67_data.getD b.val zero) from funext source_67_chunks]
  decide +kernel

theorem orbit_c5_step_67 : checkStep 2 (original .c5) witness_c5 67 = true := by
  unfold checkStep
  rw [source_67]
  decide +kernel

private def source_68_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨248956177699115876966553076953044373252930404755774438954127371910421807226892281824907401880918948212246287665990771597948108778338651634938226067433689448448, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_68_0 : sourceChunk .c5 68 0 =
    source_68_data.getD 0 zero := by decide +kernel

private theorem source_68_1 : sourceChunk .c5 68 1 =
    source_68_data.getD 1 zero := by decide +kernel

private theorem source_68_2 : sourceChunk .c5 68 2 =
    source_68_data.getD 2 zero := by decide +kernel

private theorem source_68_3 : sourceChunk .c5 68 3 =
    source_68_data.getD 3 zero := by decide +kernel

private theorem source_68_4 : sourceChunk .c5 68 4 =
    source_68_data.getD 4 zero := by decide +kernel

private theorem source_68_5 : sourceChunk .c5 68 5 =
    source_68_data.getD 5 zero := by decide +kernel

private theorem source_68_chunks (b : Fin 6) : sourceChunk .c5 68 b =
    source_68_data.getD b.val zero := by
  fin_cases b
  · exact source_68_0
  · exact source_68_1
  · exact source_68_2
  · exact source_68_3
  · exact source_68_4
  · exact source_68_5

private theorem source_68 : pack 2 (original .c5 68) = (⟨248956177699115876966553076953044373252930404755774438954127371910421807226892281824907401880918948212246287665990771597948108778338651634938226067433689448448, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 68 =
    (fun b => source_68_data.getD b.val zero) from funext source_68_chunks]
  decide +kernel

theorem orbit_c5_step_68 : checkStep 2 (original .c5) witness_c5 68 = true := by
  unfold checkStep
  rw [source_68]
  decide +kernel

private def source_69_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨248959766097628049090415498125891298150607482050602534947346559945187989897079928889737992753201775117780788202334147829980345950469712337627514706143339347968, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_69_0 : sourceChunk .c5 69 0 =
    source_69_data.getD 0 zero := by decide +kernel

private theorem source_69_1 : sourceChunk .c5 69 1 =
    source_69_data.getD 1 zero := by decide +kernel

private theorem source_69_2 : sourceChunk .c5 69 2 =
    source_69_data.getD 2 zero := by decide +kernel

private theorem source_69_3 : sourceChunk .c5 69 3 =
    source_69_data.getD 3 zero := by decide +kernel

private theorem source_69_4 : sourceChunk .c5 69 4 =
    source_69_data.getD 4 zero := by decide +kernel

private theorem source_69_5 : sourceChunk .c5 69 5 =
    source_69_data.getD 5 zero := by decide +kernel

private theorem source_69_chunks (b : Fin 6) : sourceChunk .c5 69 b =
    source_69_data.getD b.val zero := by
  fin_cases b
  · exact source_69_0
  · exact source_69_1
  · exact source_69_2
  · exact source_69_3
  · exact source_69_4
  · exact source_69_5

private theorem source_69 : pack 2 (original .c5 69) = (⟨248959766097628049090415498125891298150607482050602534947346559945187989897079928889737992753201775117780788202334147829980345950469712337627514706143339347968, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 69 =
    (fun b => source_69_data.getD b.val zero) from funext source_69_chunks]
  decide +kernel

theorem orbit_c5_step_69 : checkStep 2 (original .c5) witness_c5 69 = true := by
  unfold checkStep
  rw [source_69]
  decide +kernel

private def source_70_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨126110728425627501700666637493912516723442087115941229148355409447054123820435481718950508759216587139438390420087340290492309375028516305475825004333546498513855570629361664, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_70_0 : sourceChunk .c5 70 0 =
    source_70_data.getD 0 zero := by decide +kernel

private theorem source_70_1 : sourceChunk .c5 70 1 =
    source_70_data.getD 1 zero := by decide +kernel

private theorem source_70_2 : sourceChunk .c5 70 2 =
    source_70_data.getD 2 zero := by decide +kernel

private theorem source_70_3 : sourceChunk .c5 70 3 =
    source_70_data.getD 3 zero := by decide +kernel

private theorem source_70_4 : sourceChunk .c5 70 4 =
    source_70_data.getD 4 zero := by decide +kernel

private theorem source_70_5 : sourceChunk .c5 70 5 =
    source_70_data.getD 5 zero := by decide +kernel

private theorem source_70_chunks (b : Fin 6) : sourceChunk .c5 70 b =
    source_70_data.getD b.val zero := by
  fin_cases b
  · exact source_70_0
  · exact source_70_1
  · exact source_70_2
  · exact source_70_3
  · exact source_70_4
  · exact source_70_5

private theorem source_70 : pack 2 (original .c5 70) = (⟨126110728425627501700666637493912516723442087115941229148355409447054123820435481718950508759216587139438390420087340290492309375028516305475825004333546498513855570629361664, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 70 =
    (fun b => source_70_data.getD b.val zero) from funext source_70_chunks]
  decide +kernel

theorem orbit_c5_step_70 : checkStep 2 (original .c5) witness_c5 70 = true := by
  unfold checkStep
  rw [source_70]
  decide +kernel

private def source_71_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨126111237103413726557343413456507857552815727564211364767502980923564301208552847985935244548126034710845157618764958708672654091792892748838709081521530750359164146375720960, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_71_0 : sourceChunk .c5 71 0 =
    source_71_data.getD 0 zero := by decide +kernel

private theorem source_71_1 : sourceChunk .c5 71 1 =
    source_71_data.getD 1 zero := by decide +kernel

private theorem source_71_2 : sourceChunk .c5 71 2 =
    source_71_data.getD 2 zero := by decide +kernel

private theorem source_71_3 : sourceChunk .c5 71 3 =
    source_71_data.getD 3 zero := by decide +kernel

private theorem source_71_4 : sourceChunk .c5 71 4 =
    source_71_data.getD 4 zero := by decide +kernel

private theorem source_71_5 : sourceChunk .c5 71 5 =
    source_71_data.getD 5 zero := by decide +kernel

private theorem source_71_chunks (b : Fin 6) : sourceChunk .c5 71 b =
    source_71_data.getD b.val zero := by
  fin_cases b
  · exact source_71_0
  · exact source_71_1
  · exact source_71_2
  · exact source_71_3
  · exact source_71_4
  · exact source_71_5

private theorem source_71 : pack 2 (original .c5 71) = (⟨126111237103413726557343413456507857552815727564211364767502980923564301208552847985935244548126034710845157618764958708672654091792892748838709081521530750359164146375720960, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c5 71 =
    (fun b => source_71_data.getD b.val zero) from funext source_71_chunks]
  decide +kernel

theorem orbit_c5_step_71 : checkStep 2 (original .c5) witness_c5 71 = true := by
  unfold checkStep
  rw [source_71]
  decide +kernel

end Brent.Paper2.Orbit
