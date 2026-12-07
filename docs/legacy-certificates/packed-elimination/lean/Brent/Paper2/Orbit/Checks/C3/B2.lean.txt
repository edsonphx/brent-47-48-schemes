import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.C3

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_48_data : Array Row := #[(⟨253347235890517, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_48_0 : sourceChunk .c3 48 0 =
    source_48_data.getD 0 zero := by decide +kernel

private theorem source_48_1 : sourceChunk .c3 48 1 =
    source_48_data.getD 1 zero := by decide +kernel

private theorem source_48_2 : sourceChunk .c3 48 2 =
    source_48_data.getD 2 zero := by decide +kernel

private theorem source_48_3 : sourceChunk .c3 48 3 =
    source_48_data.getD 3 zero := by decide +kernel

private theorem source_48_4 : sourceChunk .c3 48 4 =
    source_48_data.getD 4 zero := by decide +kernel

private theorem source_48_5 : sourceChunk .c3 48 5 =
    source_48_data.getD 5 zero := by decide +kernel

private theorem source_48_chunks (b : Fin 6) : sourceChunk .c3 48 b =
    source_48_data.getD b.val zero := by
  fin_cases b
  · exact source_48_0
  · exact source_48_1
  · exact source_48_2
  · exact source_48_3
  · exact source_48_4
  · exact source_48_5

private theorem source_48 : pack 2 (original .c3 48) = (⟨253347235890517, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 48 =
    (fun b => source_48_data.getD b.val zero) from funext source_48_chunks]
  decide +kernel

theorem orbit_c3_step_48 : checkStep 2 (original .c3) witness_c3 48 = true := by
  unfold checkStep
  rw [source_48]
  decide +kernel

private def source_49_data : Array Row := #[(⟨253349845794816, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_49_0 : sourceChunk .c3 49 0 =
    source_49_data.getD 0 zero := by decide +kernel

private theorem source_49_1 : sourceChunk .c3 49 1 =
    source_49_data.getD 1 zero := by decide +kernel

private theorem source_49_2 : sourceChunk .c3 49 2 =
    source_49_data.getD 2 zero := by decide +kernel

private theorem source_49_3 : sourceChunk .c3 49 3 =
    source_49_data.getD 3 zero := by decide +kernel

private theorem source_49_4 : sourceChunk .c3 49 4 =
    source_49_data.getD 4 zero := by decide +kernel

private theorem source_49_5 : sourceChunk .c3 49 5 =
    source_49_data.getD 5 zero := by decide +kernel

private theorem source_49_chunks (b : Fin 6) : sourceChunk .c3 49 b =
    source_49_data.getD b.val zero := by
  fin_cases b
  · exact source_49_0
  · exact source_49_1
  · exact source_49_2
  · exact source_49_3
  · exact source_49_4
  · exact source_49_5

private theorem source_49 : pack 2 (original .c3 49) = (⟨253349845794816, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 49 =
    (fun b => source_49_data.getD b.val zero) from funext source_49_chunks]
  decide +kernel

theorem orbit_c3_step_49 : checkStep 2 (original .c3) witness_c3 49 = true := by
  unfold checkStep
  rw [source_49]
  decide +kernel

private def source_50_data : Array Row := #[(⟨54869516185573089490088493056, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_50_0 : sourceChunk .c3 50 0 =
    source_50_data.getD 0 zero := by decide +kernel

private theorem source_50_1 : sourceChunk .c3 50 1 =
    source_50_data.getD 1 zero := by decide +kernel

private theorem source_50_2 : sourceChunk .c3 50 2 =
    source_50_data.getD 2 zero := by decide +kernel

private theorem source_50_3 : sourceChunk .c3 50 3 =
    source_50_data.getD 3 zero := by decide +kernel

private theorem source_50_4 : sourceChunk .c3 50 4 =
    source_50_data.getD 4 zero := by decide +kernel

private theorem source_50_5 : sourceChunk .c3 50 5 =
    source_50_data.getD 5 zero := by decide +kernel

private theorem source_50_chunks (b : Fin 6) : sourceChunk .c3 50 b =
    source_50_data.getD b.val zero := by
  fin_cases b
  · exact source_50_0
  · exact source_50_1
  · exact source_50_2
  · exact source_50_3
  · exact source_50_4
  · exact source_50_5

private theorem source_50 : pack 2 (original .c3 50) = (⟨54869516185573089490088493056, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 50 =
    (fun b => source_50_data.getD b.val zero) from funext source_50_chunks]
  decide +kernel

theorem orbit_c3_step_50 : checkStep 2 (original .c3) witness_c3 50 = true := by
  unfold checkStep
  rw [source_50]
  decide +kernel

private def source_51_data : Array Row := #[(⟨54870392542766628145767383040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_51_0 : sourceChunk .c3 51 0 =
    source_51_data.getD 0 zero := by decide +kernel

private theorem source_51_1 : sourceChunk .c3 51 1 =
    source_51_data.getD 1 zero := by decide +kernel

private theorem source_51_2 : sourceChunk .c3 51 2 =
    source_51_data.getD 2 zero := by decide +kernel

private theorem source_51_3 : sourceChunk .c3 51 3 =
    source_51_data.getD 3 zero := by decide +kernel

private theorem source_51_4 : sourceChunk .c3 51 4 =
    source_51_data.getD 4 zero := by decide +kernel

private theorem source_51_5 : sourceChunk .c3 51 5 =
    source_51_data.getD 5 zero := by decide +kernel

private theorem source_51_chunks (b : Fin 6) : sourceChunk .c3 51 b =
    source_51_data.getD b.val zero := by
  fin_cases b
  · exact source_51_0
  · exact source_51_1
  · exact source_51_2
  · exact source_51_3
  · exact source_51_4
  · exact source_51_5

private theorem source_51 : pack 2 (original .c3 51) = (⟨54870392542766628145767383040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 51 =
    (fun b => source_51_data.getD b.val zero) from funext source_51_chunks]
  decide +kernel

theorem orbit_c3_step_51 : checkStep 2 (original .c3) witness_c3 51 = true := by
  unfold checkStep
  rw [source_51]
  decide +kernel

private def source_52_data : Array Row := #[(⟨1203238453342823595860523258145687608492032, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_52_0 : sourceChunk .c3 52 0 =
    source_52_data.getD 0 zero := by decide +kernel

private theorem source_52_1 : sourceChunk .c3 52 1 =
    source_52_data.getD 1 zero := by decide +kernel

private theorem source_52_2 : sourceChunk .c3 52 2 =
    source_52_data.getD 2 zero := by decide +kernel

private theorem source_52_3 : sourceChunk .c3 52 3 =
    source_52_data.getD 3 zero := by decide +kernel

private theorem source_52_4 : sourceChunk .c3 52 4 =
    source_52_data.getD 4 zero := by decide +kernel

private theorem source_52_5 : sourceChunk .c3 52 5 =
    source_52_data.getD 5 zero := by decide +kernel

private theorem source_52_chunks (b : Fin 6) : sourceChunk .c3 52 b =
    source_52_data.getD b.val zero := by
  fin_cases b
  · exact source_52_0
  · exact source_52_1
  · exact source_52_2
  · exact source_52_3
  · exact source_52_4
  · exact source_52_5

private theorem source_52 : pack 2 (original .c3 52) = (⟨1203238453342823595860523258145687608492032, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 52 =
    (fun b => source_52_data.getD b.val zero) from funext source_52_chunks]
  decide +kernel

theorem orbit_c3_step_52 : checkStep 2 (original .c3) witness_c3 52 = true := by
  unfold checkStep
  rw [source_52]
  decide +kernel

private def source_53_data : Array Row := #[(⟨1203421301358608569296258941837462210609152, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_53_0 : sourceChunk .c3 53 0 =
    source_53_data.getD 0 zero := by decide +kernel

private theorem source_53_1 : sourceChunk .c3 53 1 =
    source_53_data.getD 1 zero := by decide +kernel

private theorem source_53_2 : sourceChunk .c3 53 2 =
    source_53_data.getD 2 zero := by decide +kernel

private theorem source_53_3 : sourceChunk .c3 53 3 =
    source_53_data.getD 3 zero := by decide +kernel

private theorem source_53_4 : sourceChunk .c3 53 4 =
    source_53_data.getD 4 zero := by decide +kernel

private theorem source_53_5 : sourceChunk .c3 53 5 =
    source_53_data.getD 5 zero := by decide +kernel

private theorem source_53_chunks (b : Fin 6) : sourceChunk .c3 53 b =
    source_53_data.getD b.val zero := by
  fin_cases b
  · exact source_53_0
  · exact source_53_1
  · exact source_53_2
  · exact source_53_3
  · exact source_53_4
  · exact source_53_5

private theorem source_53 : pack 2 (original .c3 53) = (⟨1203421301358608569296258941837462210609152, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 53 =
    (fun b => source_53_data.getD b.val zero) from funext source_53_chunks]
  decide +kernel

theorem orbit_c3_step_53 : checkStep 2 (original .c3) witness_c3 53 = true := by
  unfold checkStep
  rw [source_53]
  decide +kernel

private def source_54_data : Array Row := #[(⟨2287345376627304769937279964819751728505347681954180366336, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_54_0 : sourceChunk .c3 54 0 =
    source_54_data.getD 0 zero := by decide +kernel

private theorem source_54_1 : sourceChunk .c3 54 1 =
    source_54_data.getD 1 zero := by decide +kernel

private theorem source_54_2 : sourceChunk .c3 54 2 =
    source_54_data.getD 2 zero := by decide +kernel

private theorem source_54_3 : sourceChunk .c3 54 3 =
    source_54_data.getD 3 zero := by decide +kernel

private theorem source_54_4 : sourceChunk .c3 54 4 =
    source_54_data.getD 4 zero := by decide +kernel

private theorem source_54_5 : sourceChunk .c3 54 5 =
    source_54_data.getD 5 zero := by decide +kernel

private theorem source_54_chunks (b : Fin 6) : sourceChunk .c3 54 b =
    source_54_data.getD b.val zero := by
  fin_cases b
  · exact source_54_0
  · exact source_54_1
  · exact source_54_2
  · exact source_54_3
  · exact source_54_4
  · exact source_54_5

private theorem source_54 : pack 2 (original .c3 54) = (⟨2287345376627304769937279964819751728505347681954180366336, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 54 =
    (fun b => source_54_data.getD b.val zero) from funext source_54_chunks]
  decide +kernel

theorem orbit_c3_step_54 : checkStep 2 (original .c3) witness_c3 54 = true := by
  unfold checkStep
  rw [source_54]
  decide +kernel

private def source_55_data : Array Row := #[(⟨2287397054411539259880668017006718198642519344828882354176, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_55_0 : sourceChunk .c3 55 0 =
    source_55_data.getD 0 zero := by decide +kernel

private theorem source_55_1 : sourceChunk .c3 55 1 =
    source_55_data.getD 1 zero := by decide +kernel

private theorem source_55_2 : sourceChunk .c3 55 2 =
    source_55_data.getD 2 zero := by decide +kernel

private theorem source_55_3 : sourceChunk .c3 55 3 =
    source_55_data.getD 3 zero := by decide +kernel

private theorem source_55_4 : sourceChunk .c3 55 4 =
    source_55_data.getD 4 zero := by decide +kernel

private theorem source_55_5 : sourceChunk .c3 55 5 =
    source_55_data.getD 5 zero := by decide +kernel

private theorem source_55_chunks (b : Fin 6) : sourceChunk .c3 55 b =
    source_55_data.getD b.val zero := by
  fin_cases b
  · exact source_55_0
  · exact source_55_1
  · exact source_55_2
  · exact source_55_3
  · exact source_55_4
  · exact source_55_5

private theorem source_55 : pack 2 (original .c3 55) = (⟨2287397054411539259880668017006718198642519344828882354176, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 55 =
    (fun b => source_55_data.getD b.val zero) from funext source_55_chunks]
  decide +kernel

theorem orbit_c3_step_55 : checkStep 2 (original .c3) witness_c3 55 = true := by
  unfold checkStep
  rw [source_55]
  decide +kernel

private def source_56_data : Array Row := #[(⟨1648654658829789222628048646029600937233300011139357719446864254596022272, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_56_0 : sourceChunk .c3 56 0 =
    source_56_data.getD 0 zero := by decide +kernel

private theorem source_56_1 : sourceChunk .c3 56 1 =
    source_56_data.getD 1 zero := by decide +kernel

private theorem source_56_2 : sourceChunk .c3 56 2 =
    source_56_data.getD 2 zero := by decide +kernel

private theorem source_56_3 : sourceChunk .c3 56 3 =
    source_56_data.getD 3 zero := by decide +kernel

private theorem source_56_4 : sourceChunk .c3 56 4 =
    source_56_data.getD 4 zero := by decide +kernel

private theorem source_56_5 : sourceChunk .c3 56 5 =
    source_56_data.getD 5 zero := by decide +kernel

private theorem source_56_chunks (b : Fin 6) : sourceChunk .c3 56 b =
    source_56_data.getD b.val zero := by
  fin_cases b
  · exact source_56_0
  · exact source_56_1
  · exact source_56_2
  · exact source_56_3
  · exact source_56_4
  · exact source_56_5

private theorem source_56 : pack 2 (original .c3 56) = (⟨1648654658829789222628048646029600937233300011139357719446864254596022272, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 56 =
    (fun b => source_56_data.getD b.val zero) from funext source_56_chunks]
  decide +kernel

theorem orbit_c3_step_56 : checkStep 2 (original .c3) witness_c3 56 = true := by
  unfold checkStep
  rw [source_56]
  decide +kernel

private def source_57_data : Array Row := #[(⟨1648654661880605039365889390911362820068959665692672819631607700657274880, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_57_0 : sourceChunk .c3 57 0 =
    source_57_data.getD 0 zero := by decide +kernel

private theorem source_57_1 : sourceChunk .c3 57 1 =
    source_57_data.getD 1 zero := by decide +kernel

private theorem source_57_2 : sourceChunk .c3 57 2 =
    source_57_data.getD 2 zero := by decide +kernel

private theorem source_57_3 : sourceChunk .c3 57 3 =
    source_57_data.getD 3 zero := by decide +kernel

private theorem source_57_4 : sourceChunk .c3 57 4 =
    source_57_data.getD 4 zero := by decide +kernel

private theorem source_57_5 : sourceChunk .c3 57 5 =
    source_57_data.getD 5 zero := by decide +kernel

private theorem source_57_chunks (b : Fin 6) : sourceChunk .c3 57 b =
    source_57_data.getD b.val zero := by
  fin_cases b
  · exact source_57_0
  · exact source_57_1
  · exact source_57_2
  · exact source_57_3
  · exact source_57_4
  · exact source_57_5

private theorem source_57 : pack 2 (original .c3 57) = (⟨1648654661880605039365889390911362820068959665692672819631607700657274880, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 57 =
    (fun b => source_57_data.getD b.val zero) from funext source_57_chunks]
  decide +kernel

theorem orbit_c3_step_57 : checkStep 2 (original .c3) witness_c3 57 = true := by
  unfold checkStep
  rw [source_57]
  decide +kernel

private def source_58_data : Array Row := #[(⟨66293575954441776969523678168655352549715870541999462688217509353764329339323603222528, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_58_0 : sourceChunk .c3 58 0 =
    source_58_data.getD 0 zero := by decide +kernel

private theorem source_58_1 : sourceChunk .c3 58 1 =
    source_58_data.getD 1 zero := by decide +kernel

private theorem source_58_2 : sourceChunk .c3 58 2 =
    source_58_data.getD 2 zero := by decide +kernel

private theorem source_58_3 : sourceChunk .c3 58 3 =
    source_58_data.getD 3 zero := by decide +kernel

private theorem source_58_4 : sourceChunk .c3 58 4 =
    source_58_data.getD 4 zero := by decide +kernel

private theorem source_58_5 : sourceChunk .c3 58 5 =
    source_58_data.getD 5 zero := by decide +kernel

private theorem source_58_chunks (b : Fin 6) : sourceChunk .c3 58 b =
    source_58_data.getD b.val zero := by
  fin_cases b
  · exact source_58_0
  · exact source_58_1
  · exact source_58_2
  · exact source_58_3
  · exact source_58_4
  · exact source_58_5

private theorem source_58 : pack 2 (original .c3 58) = (⟨66293575954441776969523678168655352549715870541999462688217509353764329339323603222528, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 58 =
    (fun b => source_58_data.getD b.val zero) from funext source_58_chunks]
  decide +kernel

theorem orbit_c3_step_58 : checkStep 2 (original .c3) witness_c3 58 = true := by
  unfold checkStep
  rw [source_58]
  decide +kernel

private def source_59_data : Array Row := #[(⟨66294529379265784606679755253843144225405397207707998047122399376086829889337195233280, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_59_0 : sourceChunk .c3 59 0 =
    source_59_data.getD 0 zero := by decide +kernel

private theorem source_59_1 : sourceChunk .c3 59 1 =
    source_59_data.getD 1 zero := by decide +kernel

private theorem source_59_2 : sourceChunk .c3 59 2 =
    source_59_data.getD 2 zero := by decide +kernel

private theorem source_59_3 : sourceChunk .c3 59 3 =
    source_59_data.getD 3 zero := by decide +kernel

private theorem source_59_4 : sourceChunk .c3 59 4 =
    source_59_data.getD 4 zero := by decide +kernel

private theorem source_59_5 : sourceChunk .c3 59 5 =
    source_59_data.getD 5 zero := by decide +kernel

private theorem source_59_chunks (b : Fin 6) : sourceChunk .c3 59 b =
    source_59_data.getD b.val zero := by
  fin_cases b
  · exact source_59_0
  · exact source_59_1
  · exact source_59_2
  · exact source_59_3
  · exact source_59_4
  · exact source_59_5

private theorem source_59 : pack 2 (original .c3 59) = (⟨66294529379265784606679755253843144225405397207707998047122399376086829889337195233280, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 59 =
    (fun b => source_59_data.getD b.val zero) from funext source_59_chunks]
  decide +kernel

theorem orbit_c3_step_59 : checkStep 2 (original .c3) witness_c3 59 = true := by
  unfold checkStep
  rw [source_59]
  decide +kernel

private def source_60_data : Array Row := #[(⟨120873370377351643696293426930423952271203669437728512474735680494777266482779940683498310475393794048, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_60_0 : sourceChunk .c3 60 0 =
    source_60_data.getD 0 zero := by decide +kernel

private theorem source_60_1 : sourceChunk .c3 60 1 =
    source_60_data.getD 1 zero := by decide +kernel

private theorem source_60_2 : sourceChunk .c3 60 2 =
    source_60_data.getD 2 zero := by decide +kernel

private theorem source_60_3 : sourceChunk .c3 60 3 =
    source_60_data.getD 3 zero := by decide +kernel

private theorem source_60_4 : sourceChunk .c3 60 4 =
    source_60_data.getD 4 zero := by decide +kernel

private theorem source_60_5 : sourceChunk .c3 60 5 =
    source_60_data.getD 5 zero := by decide +kernel

private theorem source_60_chunks (b : Fin 6) : sourceChunk .c3 60 b =
    source_60_data.getD b.val zero := by
  fin_cases b
  · exact source_60_0
  · exact source_60_1
  · exact source_60_2
  · exact source_60_3
  · exact source_60_4
  · exact source_60_5

private theorem source_60 : pack 2 (original .c3 60) = (⟨120873370377351643696293426930423952271203669437728512474735680494777266482779940683498310475393794048, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 60 =
    (fun b => source_60_data.getD b.val zero) from funext source_60_chunks]
  decide +kernel

theorem orbit_c3_step_60 : checkStep 2 (original .c3) witness_c3 60 = true := by
  unfold checkStep
  rw [source_60]
  decide +kernel

private def source_61_data : Array Row := #[(⟨120873485623075777752536700054012052062231285863516463642542453535333654735677083495786890569543843840, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_61_0 : sourceChunk .c3 61 0 =
    source_61_data.getD 0 zero := by decide +kernel

private theorem source_61_1 : sourceChunk .c3 61 1 =
    source_61_data.getD 1 zero := by decide +kernel

private theorem source_61_2 : sourceChunk .c3 61 2 =
    source_61_data.getD 2 zero := by decide +kernel

private theorem source_61_3 : sourceChunk .c3 61 3 =
    source_61_data.getD 3 zero := by decide +kernel

private theorem source_61_4 : sourceChunk .c3 61 4 =
    source_61_data.getD 4 zero := by decide +kernel

private theorem source_61_5 : sourceChunk .c3 61 5 =
    source_61_data.getD 5 zero := by decide +kernel

private theorem source_61_chunks (b : Fin 6) : sourceChunk .c3 61 b =
    source_61_data.getD b.val zero := by
  fin_cases b
  · exact source_61_0
  · exact source_61_1
  · exact source_61_2
  · exact source_61_3
  · exact source_61_4
  · exact source_61_5

private theorem source_61 : pack 2 (original .c3 61) = (⟨120873485623075777752536700054012052062231285863516463642542453535333654735677083495786890569543843840, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 61 =
    (fun b => source_61_data.getD b.val zero) from funext source_61_chunks]
  decide +kernel

theorem orbit_c3_step_61 : checkStep 2 (original .c3) witness_c3 61 = true := by
  unfold checkStep
  rw [source_61]
  decide +kernel

private def source_62_data : Array Row := #[(⟨43889567614041223559121558182828627288925915714360425143485246436350298533221162470549622301388974150119459913728, 0⟩ : Row), (⟨22779284832290558294598820057895526731061724265737836354907607124329557899146824884723872678605341854841331806896128, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_62_0 : sourceChunk .c3 62 0 =
    source_62_data.getD 0 zero := by decide +kernel

private theorem source_62_1 : sourceChunk .c3 62 1 =
    source_62_data.getD 1 zero := by decide +kernel

private theorem source_62_2 : sourceChunk .c3 62 2 =
    source_62_data.getD 2 zero := by decide +kernel

private theorem source_62_3 : sourceChunk .c3 62 3 =
    source_62_data.getD 3 zero := by decide +kernel

private theorem source_62_4 : sourceChunk .c3 62 4 =
    source_62_data.getD 4 zero := by decide +kernel

private theorem source_62_5 : sourceChunk .c3 62 5 =
    source_62_data.getD 5 zero := by decide +kernel

private theorem source_62_chunks (b : Fin 6) : sourceChunk .c3 62 b =
    source_62_data.getD b.val zero := by
  fin_cases b
  · exact source_62_0
  · exact source_62_1
  · exact source_62_2
  · exact source_62_3
  · exact source_62_4
  · exact source_62_5

private theorem source_62 : pack 2 (original .c3 62) = (⟨22823174399904599518157941616078355358350650181452196780051092370765908197680046047194422300906730828991451266809856, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 62 =
    (fun b => source_62_data.getD b.val zero) from funext source_62_chunks]
  decide +kernel

theorem orbit_c3_step_62 : checkStep 2 (original .c3) witness_c3 62 = true := by
  unfold checkStep
  rw [source_62]
  decide +kernel

private def source_63_data : Array Row := #[(⟨44222029346251316129121717989782120890534625534828515775474854554151450601459589349227436771273401341783759126528, 0⟩ : Row), (⟨22779284832290558294598820057895526731061724265737836354907607124329557899146824884723872678605341854841331806896128, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_63_0 : sourceChunk .c3 63 0 =
    source_63_data.getD 0 zero := by decide +kernel

private theorem source_63_1 : sourceChunk .c3 63 1 =
    source_63_data.getD 1 zero := by decide +kernel

private theorem source_63_2 : sourceChunk .c3 63 2 =
    source_63_data.getD 2 zero := by decide +kernel

private theorem source_63_3 : sourceChunk .c3 63 3 =
    source_63_data.getD 3 zero := by decide +kernel

private theorem source_63_4 : sourceChunk .c3 63 4 =
    source_63_data.getD 4 zero := by decide +kernel

private theorem source_63_5 : sourceChunk .c3 63 5 =
    source_63_data.getD 5 zero := by decide +kernel

private theorem source_63_chunks (b : Fin 6) : sourceChunk .c3 63 b =
    source_63_data.getD b.val zero := by
  fin_cases b
  · exact source_63_0
  · exact source_63_1
  · exact source_63_2
  · exact source_63_3
  · exact source_63_4
  · exact source_63_5

private theorem source_63 : pack 2 (original .c3 63) = (⟨22823506861636809610727941775885308851952258891272664870683081978883709349748284474073100115376615256183115566022656, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 63 =
    (fun b => source_63_data.getD b.val zero) from funext source_63_chunks]
  decide +kernel

theorem orbit_c3_step_63 : checkStep 2 (original .c3) witness_c3 63 = true := by
  unfold checkStep
  rw [source_63]
  decide +kernel

private def source_64_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨9326791067653378080096679928782092597318772439943443832280995491694031319534865927917932633464623483789322547833669179515657519104, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_64_0 : sourceChunk .c3 64 0 =
    source_64_data.getD 0 zero := by decide +kernel

private theorem source_64_1 : sourceChunk .c3 64 1 =
    source_64_data.getD 1 zero := by decide +kernel

private theorem source_64_2 : sourceChunk .c3 64 2 =
    source_64_data.getD 2 zero := by decide +kernel

private theorem source_64_3 : sourceChunk .c3 64 3 =
    source_64_data.getD 3 zero := by decide +kernel

private theorem source_64_4 : sourceChunk .c3 64 4 =
    source_64_data.getD 4 zero := by decide +kernel

private theorem source_64_5 : sourceChunk .c3 64 5 =
    source_64_data.getD 5 zero := by decide +kernel

private theorem source_64_chunks (b : Fin 6) : sourceChunk .c3 64 b =
    source_64_data.getD b.val zero := by
  fin_cases b
  · exact source_64_0
  · exact source_64_1
  · exact source_64_2
  · exact source_64_3
  · exact source_64_4
  · exact source_64_5

private theorem source_64 : pack 2 (original .c3 64) = (⟨9326791067653378080096679928782092597318772439943443832280995491694031319534865927917932633464623483789322547833669179515657519104, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 64 =
    (fun b => source_64_data.getD b.val zero) from funext source_64_chunks]
  decide +kernel

theorem orbit_c3_step_64 : checkStep 2 (original .c3) witness_c3 64 = true := by
  unfold checkStep
  rw [source_64]
  decide +kernel

private def source_65_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨9326958934531939258467044895125721813220020452320050536801443453316781545756759834643075640455917329614301369087192365001999384576, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_65_0 : sourceChunk .c3 65 0 =
    source_65_data.getD 0 zero := by decide +kernel

private theorem source_65_1 : sourceChunk .c3 65 1 =
    source_65_data.getD 1 zero := by decide +kernel

private theorem source_65_2 : sourceChunk .c3 65 2 =
    source_65_data.getD 2 zero := by decide +kernel

private theorem source_65_3 : sourceChunk .c3 65 3 =
    source_65_data.getD 3 zero := by decide +kernel

private theorem source_65_4 : sourceChunk .c3 65 4 =
    source_65_data.getD 4 zero := by decide +kernel

private theorem source_65_5 : sourceChunk .c3 65 5 =
    source_65_data.getD 5 zero := by decide +kernel

private theorem source_65_chunks (b : Fin 6) : sourceChunk .c3 65 b =
    source_65_data.getD b.val zero := by
  fin_cases b
  · exact source_65_0
  · exact source_65_1
  · exact source_65_2
  · exact source_65_3
  · exact source_65_4
  · exact source_65_5

private theorem source_65 : pack 2 (original .c3 65) = (⟨9326958934531939258467044895125721813220020452320050536801443453316781545756759834643075640455917329614301369087192365001999384576, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 65 =
    (fun b => source_65_data.getD b.val zero) from funext source_65_chunks]
  decide +kernel

theorem orbit_c3_step_65 : checkStep 2 (original .c3) witness_c3 65 = true := by
  unfold checkStep
  rw [source_65]
  decide +kernel

private def source_66_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨2393566023601764216199659210889480997140830749047108411538138018125029291371676925620844960398577130253973399853943769868054230788457091481731072, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_66_0 : sourceChunk .c3 66 0 =
    source_66_data.getD 0 zero := by decide +kernel

private theorem source_66_1 : sourceChunk .c3 66 1 =
    source_66_data.getD 1 zero := by decide +kernel

private theorem source_66_2 : sourceChunk .c3 66 2 =
    source_66_data.getD 2 zero := by decide +kernel

private theorem source_66_3 : sourceChunk .c3 66 3 =
    source_66_data.getD 3 zero := by decide +kernel

private theorem source_66_4 : sourceChunk .c3 66 4 =
    source_66_data.getD 4 zero := by decide +kernel

private theorem source_66_5 : sourceChunk .c3 66 5 =
    source_66_data.getD 5 zero := by decide +kernel

private theorem source_66_chunks (b : Fin 6) : sourceChunk .c3 66 b =
    source_66_data.getD b.val zero := by
  fin_cases b
  · exact source_66_0
  · exact source_66_1
  · exact source_66_2
  · exact source_66_3
  · exact source_66_4
  · exact source_66_5

private theorem source_66 : pack 2 (original .c3 66) = (⟨2393566023601764216199659210889480997140830749047108411538138018125029291371676925620844960398577130253973399853943769868054230788457091481731072, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 66 =
    (fun b => source_66_data.getD b.val zero) from funext source_66_chunks]
  decide +kernel

theorem orbit_c3_step_66 : checkStep 2 (original .c3) witness_c3 66 = true := by
  unfold checkStep
  rw [source_66]
  decide +kernel

private def source_67_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨2393591805751296659121226900084889979492541262879837135499874717377146246646874385535872270546006095299819145188960506125495819745464364633686016, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_67_0 : sourceChunk .c3 67 0 =
    source_67_data.getD 0 zero := by decide +kernel

private theorem source_67_1 : sourceChunk .c3 67 1 =
    source_67_data.getD 1 zero := by decide +kernel

private theorem source_67_2 : sourceChunk .c3 67 2 =
    source_67_data.getD 2 zero := by decide +kernel

private theorem source_67_3 : sourceChunk .c3 67 3 =
    source_67_data.getD 3 zero := by decide +kernel

private theorem source_67_4 : sourceChunk .c3 67 4 =
    source_67_data.getD 4 zero := by decide +kernel

private theorem source_67_5 : sourceChunk .c3 67 5 =
    source_67_data.getD 5 zero := by decide +kernel

private theorem source_67_chunks (b : Fin 6) : sourceChunk .c3 67 b =
    source_67_data.getD b.val zero := by
  fin_cases b
  · exact source_67_0
  · exact source_67_1
  · exact source_67_2
  · exact source_67_3
  · exact source_67_4
  · exact source_67_5

private theorem source_67 : pack 2 (original .c3 67) = (⟨2393591805751296659121226900084889979492541262879837135499874717377146246646874385535872270546006095299819145188960506125495819745464364633686016, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 67 =
    (fun b => source_67_data.getD b.val zero) from funext source_67_chunks]
  decide +kernel

theorem orbit_c3_step_67 : checkStep 2 (original .c3) witness_c3 67 = true := by
  unfold checkStep
  rw [source_67]
  decide +kernel

private def source_68_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨848808096739386934798378813641357076426974184469376678853535804117759891110124025781211018430679335887372192547352382207560556684155793004311696192710859816960, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_68_0 : sourceChunk .c3 68 0 =
    source_68_data.getD 0 zero := by decide +kernel

private theorem source_68_1 : sourceChunk .c3 68 1 =
    source_68_data.getD 1 zero := by decide +kernel

private theorem source_68_2 : sourceChunk .c3 68 2 =
    source_68_data.getD 2 zero := by decide +kernel

private theorem source_68_3 : sourceChunk .c3 68 3 =
    source_68_data.getD 3 zero := by decide +kernel

private theorem source_68_4 : sourceChunk .c3 68 4 =
    source_68_data.getD 4 zero := by decide +kernel

private theorem source_68_5 : sourceChunk .c3 68 5 =
    source_68_data.getD 5 zero := by decide +kernel

private theorem source_68_chunks (b : Fin 6) : sourceChunk .c3 68 b =
    source_68_data.getD b.val zero := by
  fin_cases b
  · exact source_68_0
  · exact source_68_1
  · exact source_68_2
  · exact source_68_3
  · exact source_68_4
  · exact source_68_5

private theorem source_68 : pack 2 (original .c3 68) = (⟨848808096739386934798378813641357076426974184469376678853535804117759891110124025781211018430679335887372192547352382207560556684155793004311696192710859816960, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 68 =
    (fun b => source_68_data.getD b.val zero) from funext source_68_chunks]
  decide +kernel

theorem orbit_c3_step_68 : checkStep 2 (original .c3) witness_c3 68 = true := by
  unfold checkStep
  rw [source_68]
  decide +kernel

private def source_69_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨848809781803278322115269256726638298850724762534275976108837440184631153442746100041915542037536560826306750087062944840917653491834787032222786284320775471104, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_69_0 : sourceChunk .c3 69 0 =
    source_69_data.getD 0 zero := by decide +kernel

private theorem source_69_1 : sourceChunk .c3 69 1 =
    source_69_data.getD 1 zero := by decide +kernel

private theorem source_69_2 : sourceChunk .c3 69 2 =
    source_69_data.getD 2 zero := by decide +kernel

private theorem source_69_3 : sourceChunk .c3 69 3 =
    source_69_data.getD 3 zero := by decide +kernel

private theorem source_69_4 : sourceChunk .c3 69 4 =
    source_69_data.getD 4 zero := by decide +kernel

private theorem source_69_5 : sourceChunk .c3 69 5 =
    source_69_data.getD 5 zero := by decide +kernel

private theorem source_69_chunks (b : Fin 6) : sourceChunk .c3 69 b =
    source_69_data.getD b.val zero := by
  fin_cases b
  · exact source_69_0
  · exact source_69_1
  · exact source_69_2
  · exact source_69_3
  · exact source_69_4
  · exact source_69_5

private theorem source_69 : pack 2 (original .c3 69) = (⟨848809781803278322115269256726638298850724762534275976108837440184631153442746100041915542037536560826306750087062944840917653491834787032222786284320775471104, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 69 =
    (fun b => source_69_data.getD b.val zero) from funext source_69_chunks]
  decide +kernel

theorem orbit_c3_step_69 : checkStep 2 (original .c3) witness_c3 69 = true := by
  unfold checkStep
  rw [source_69]
  decide +kernel

private def source_70_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨65938671516239824913786294900796896777196826788210024236544683645194316502439158241113768684535427399686560403271728858931529669154548152312709073238680966664325758418157568, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_70_0 : sourceChunk .c3 70 0 =
    source_70_data.getD 0 zero := by decide +kernel

private theorem source_70_1 : sourceChunk .c3 70 1 =
    source_70_data.getD 1 zero := by decide +kernel

private theorem source_70_2 : sourceChunk .c3 70 2 =
    source_70_data.getD 2 zero := by decide +kernel

private theorem source_70_3 : sourceChunk .c3 70 3 =
    source_70_data.getD 3 zero := by decide +kernel

private theorem source_70_4 : sourceChunk .c3 70 4 =
    source_70_data.getD 4 zero := by decide +kernel

private theorem source_70_5 : sourceChunk .c3 70 5 =
    source_70_data.getD 5 zero := by decide +kernel

private theorem source_70_chunks (b : Fin 6) : sourceChunk .c3 70 b =
    source_70_data.getD b.val zero := by
  fin_cases b
  · exact source_70_0
  · exact source_70_1
  · exact source_70_2
  · exact source_70_3
  · exact source_70_4
  · exact source_70_5

private theorem source_70 : pack 2 (original .c3 70) = (⟨65938671516239824913786294900796896777196826788210024236544683645194316502439158241113768684535427399686560403271728858931529669154548152312709073238680966664325758418157568, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 70 =
    (fun b => source_70_data.getD b.val zero) from funext source_70_chunks]
  decide +kernel

theorem orbit_c3_step_70 : checkStep 2 (original .c3) witness_c3 70 = true := by
  unfold checkStep
  rw [source_70]
  decide +kernel

private def source_71_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨65939856205246708262257991222498632445521663899484876928824504085499805759997828321504243884691704742921068508670555029933596387628862740834225404484972109294046928741335040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_71_0 : sourceChunk .c3 71 0 =
    source_71_data.getD 0 zero := by decide +kernel

private theorem source_71_1 : sourceChunk .c3 71 1 =
    source_71_data.getD 1 zero := by decide +kernel

private theorem source_71_2 : sourceChunk .c3 71 2 =
    source_71_data.getD 2 zero := by decide +kernel

private theorem source_71_3 : sourceChunk .c3 71 3 =
    source_71_data.getD 3 zero := by decide +kernel

private theorem source_71_4 : sourceChunk .c3 71 4 =
    source_71_data.getD 4 zero := by decide +kernel

private theorem source_71_5 : sourceChunk .c3 71 5 =
    source_71_data.getD 5 zero := by decide +kernel

private theorem source_71_chunks (b : Fin 6) : sourceChunk .c3 71 b =
    source_71_data.getD b.val zero := by
  fin_cases b
  · exact source_71_0
  · exact source_71_1
  · exact source_71_2
  · exact source_71_3
  · exact source_71_4
  · exact source_71_5

private theorem source_71 : pack 2 (original .c3 71) = (⟨65939856205246708262257991222498632445521663899484876928824504085499805759997828321504243884691704742921068508670555029933596387628862740834225404484972109294046928741335040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .c3 71 =
    (fun b => source_71_data.getD b.val zero) from funext source_71_chunks]
  decide +kernel

theorem orbit_c3_step_71 : checkStep 2 (original .c3) witness_c3 71 = true := by
  unfold checkStep
  rw [source_71]
  decide +kernel

end Brent.Paper2.Orbit
