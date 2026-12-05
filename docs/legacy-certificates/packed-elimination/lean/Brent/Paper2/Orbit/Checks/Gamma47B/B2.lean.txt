import Brent.Paper2.Orbit.CheckBlocks
import Brent.Paper2.Orbit.Witnesses.Gamma47B

namespace Brent.Paper2.Orbit
open Brent.PackedRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def source_48_data : Array Row := #[(⟨97908074479627, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_48_0 : sourceChunk .gamma47B 48 0 =
    source_48_data.getD 0 zero := by decide +kernel

private theorem source_48_1 : sourceChunk .gamma47B 48 1 =
    source_48_data.getD 1 zero := by decide +kernel

private theorem source_48_2 : sourceChunk .gamma47B 48 2 =
    source_48_data.getD 2 zero := by decide +kernel

private theorem source_48_3 : sourceChunk .gamma47B 48 3 =
    source_48_data.getD 3 zero := by decide +kernel

private theorem source_48_4 : sourceChunk .gamma47B 48 4 =
    source_48_data.getD 4 zero := by decide +kernel

private theorem source_48_5 : sourceChunk .gamma47B 48 5 =
    source_48_data.getD 5 zero := by decide +kernel

private theorem source_48_chunks (b : Fin 6) : sourceChunk .gamma47B 48 b =
    source_48_data.getD b.val zero := by
  fin_cases b
  · exact source_48_0
  · exact source_48_1
  · exact source_48_2
  · exact source_48_3
  · exact source_48_4
  · exact source_48_5

private theorem source_48 : pack 2 (original .gamma47B 48) = (⟨97908074479627, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 48 =
    (fun b => source_48_data.getD b.val zero) from funext source_48_chunks]
  decide +kernel

theorem orbit_gamma47B_step_48 : checkStep 2 (original .gamma47B) witness_gamma47B 48 = true := by
  unfold checkStep
  rw [source_48]
  decide +kernel

private def source_49_data : Array Row := #[(⟨97908344029184, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_49_0 : sourceChunk .gamma47B 49 0 =
    source_49_data.getD 0 zero := by decide +kernel

private theorem source_49_1 : sourceChunk .gamma47B 49 1 =
    source_49_data.getD 1 zero := by decide +kernel

private theorem source_49_2 : sourceChunk .gamma47B 49 2 =
    source_49_data.getD 2 zero := by decide +kernel

private theorem source_49_3 : sourceChunk .gamma47B 49 3 =
    source_49_data.getD 3 zero := by decide +kernel

private theorem source_49_4 : sourceChunk .gamma47B 49 4 =
    source_49_data.getD 4 zero := by decide +kernel

private theorem source_49_5 : sourceChunk .gamma47B 49 5 =
    source_49_data.getD 5 zero := by decide +kernel

private theorem source_49_chunks (b : Fin 6) : sourceChunk .gamma47B 49 b =
    source_49_data.getD b.val zero := by
  fin_cases b
  · exact source_49_0
  · exact source_49_1
  · exact source_49_2
  · exact source_49_3
  · exact source_49_4
  · exact source_49_5

private theorem source_49 : pack 2 (original .gamma47B 49) = (⟨97908344029184, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 49 =
    (fun b => source_49_data.getD b.val zero) from funext source_49_chunks]
  decide +kernel

theorem orbit_gamma47B_step_49 : checkStep 2 (original .gamma47B) witness_gamma47B 49 = true := by
  unfold checkStep
  rw [source_49]
  decide +kernel

private def source_50_data : Array Row := #[(⟨1032422649954552489896312832, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_50_0 : sourceChunk .gamma47B 50 0 =
    source_50_data.getD 0 zero := by decide +kernel

private theorem source_50_1 : sourceChunk .gamma47B 50 1 =
    source_50_data.getD 1 zero := by decide +kernel

private theorem source_50_2 : sourceChunk .gamma47B 50 2 =
    source_50_data.getD 2 zero := by decide +kernel

private theorem source_50_3 : sourceChunk .gamma47B 50 3 =
    source_50_data.getD 3 zero := by decide +kernel

private theorem source_50_4 : sourceChunk .gamma47B 50 4 =
    source_50_data.getD 4 zero := by decide +kernel

private theorem source_50_5 : sourceChunk .gamma47B 50 5 =
    source_50_data.getD 5 zero := by decide +kernel

private theorem source_50_chunks (b : Fin 6) : sourceChunk .gamma47B 50 b =
    source_50_data.getD b.val zero := by
  fin_cases b
  · exact source_50_0
  · exact source_50_1
  · exact source_50_2
  · exact source_50_3
  · exact source_50_4
  · exact source_50_5

private theorem source_50 : pack 2 (original .gamma47B 50) = (⟨1032422649954552489896312832, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 50 =
    (fun b => source_50_data.getD b.val zero) from funext source_50_chunks]
  decide +kernel

theorem orbit_gamma47B_step_50 : checkStep 2 (original .gamma47B) witness_gamma47B 50 = true := by
  unfold checkStep
  rw [source_50]
  decide +kernel

private def source_51_data : Array Row := #[(⟨1032502948627846172877258752, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_51_0 : sourceChunk .gamma47B 51 0 =
    source_51_data.getD 0 zero := by decide +kernel

private theorem source_51_1 : sourceChunk .gamma47B 51 1 =
    source_51_data.getD 1 zero := by decide +kernel

private theorem source_51_2 : sourceChunk .gamma47B 51 2 =
    source_51_data.getD 2 zero := by decide +kernel

private theorem source_51_3 : sourceChunk .gamma47B 51 3 =
    source_51_data.getD 3 zero := by decide +kernel

private theorem source_51_4 : sourceChunk .gamma47B 51 4 =
    source_51_data.getD 4 zero := by decide +kernel

private theorem source_51_5 : sourceChunk .gamma47B 51 5 =
    source_51_data.getD 5 zero := by decide +kernel

private theorem source_51_chunks (b : Fin 6) : sourceChunk .gamma47B 51 b =
    source_51_data.getD b.val zero := by
  fin_cases b
  · exact source_51_0
  · exact source_51_1
  · exact source_51_2
  · exact source_51_3
  · exact source_51_4
  · exact source_51_5

private theorem source_51 : pack 2 (original .gamma47B 51) = (⟨1032502948627846172877258752, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 51 =
    (fun b => source_51_data.getD b.val zero) from funext source_51_chunks]
  decide +kernel

theorem orbit_gamma47B_step_51 : checkStep 2 (original .gamma47B) witness_gamma47B 51 = true := by
  unfold checkStep
  rw [source_51]
  decide +kernel

private def source_52_data : Array Row := #[(⟨4233793209231425556686506566392369702240256, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_52_0 : sourceChunk .gamma47B 52 0 =
    source_52_data.getD 0 zero := by decide +kernel

private theorem source_52_1 : sourceChunk .gamma47B 52 1 =
    source_52_data.getD 1 zero := by decide +kernel

private theorem source_52_2 : sourceChunk .gamma47B 52 2 =
    source_52_data.getD 2 zero := by decide +kernel

private theorem source_52_3 : sourceChunk .gamma47B 52 3 =
    source_52_data.getD 3 zero := by decide +kernel

private theorem source_52_4 : sourceChunk .gamma47B 52 4 =
    source_52_data.getD 4 zero := by decide +kernel

private theorem source_52_5 : sourceChunk .gamma47B 52 5 =
    source_52_data.getD 5 zero := by decide +kernel

private theorem source_52_chunks (b : Fin 6) : sourceChunk .gamma47B 52 b =
    source_52_data.getD b.val zero := by
  fin_cases b
  · exact source_52_0
  · exact source_52_1
  · exact source_52_2
  · exact source_52_3
  · exact source_52_4
  · exact source_52_5

private theorem source_52 : pack 2 (original .gamma47B 52) = (⟨4233793209231425556686506566392369702240256, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 52 =
    (fun b => source_52_data.getD b.val zero) from funext source_52_chunks]
  decide +kernel

theorem orbit_gamma47B_step_52 : checkStep 2 (original .gamma47B) witness_gamma47B 52 = true := by
  unfold checkStep
  rw [source_52]
  decide +kernel

private def source_53_data : Array Row := #[(⟨4233815889182994442538388286874026120314880, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_53_0 : sourceChunk .gamma47B 53 0 =
    source_53_data.getD 0 zero := by decide +kernel

private theorem source_53_1 : sourceChunk .gamma47B 53 1 =
    source_53_data.getD 1 zero := by decide +kernel

private theorem source_53_2 : sourceChunk .gamma47B 53 2 =
    source_53_data.getD 2 zero := by decide +kernel

private theorem source_53_3 : sourceChunk .gamma47B 53 3 =
    source_53_data.getD 3 zero := by decide +kernel

private theorem source_53_4 : sourceChunk .gamma47B 53 4 =
    source_53_data.getD 4 zero := by decide +kernel

private theorem source_53_5 : sourceChunk .gamma47B 53 5 =
    source_53_data.getD 5 zero := by decide +kernel

private theorem source_53_chunks (b : Fin 6) : sourceChunk .gamma47B 53 b =
    source_53_data.getD b.val zero := by
  fin_cases b
  · exact source_53_0
  · exact source_53_1
  · exact source_53_2
  · exact source_53_3
  · exact source_53_4
  · exact source_53_5

private theorem source_53 : pack 2 (original .gamma47B 53) = (⟨4233815889182994442538388286874026120314880, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 53 =
    (fun b => source_53_data.getD b.val zero) from funext source_53_chunks]
  decide +kernel

theorem orbit_gamma47B_step_53 : checkStep 2 (original .gamma47B) witness_gamma47B 53 = true := by
  unfold checkStep
  rw [source_53]
  decide +kernel

private def source_54_data : Array Row := #[(⟨4722097666266420432918966052671391423866845037404922839040, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_54_0 : sourceChunk .gamma47B 54 0 =
    source_54_data.getD 0 zero := by decide +kernel

private theorem source_54_1 : sourceChunk .gamma47B 54 1 =
    source_54_data.getD 1 zero := by decide +kernel

private theorem source_54_2 : sourceChunk .gamma47B 54 2 =
    source_54_data.getD 2 zero := by decide +kernel

private theorem source_54_3 : sourceChunk .gamma47B 54 3 =
    source_54_data.getD 3 zero := by decide +kernel

private theorem source_54_4 : sourceChunk .gamma47B 54 4 =
    source_54_data.getD 4 zero := by decide +kernel

private theorem source_54_5 : sourceChunk .gamma47B 54 5 =
    source_54_data.getD 5 zero := by decide +kernel

private theorem source_54_chunks (b : Fin 6) : sourceChunk .gamma47B 54 b =
    source_54_data.getD b.val zero := by
  fin_cases b
  · exact source_54_0
  · exact source_54_1
  · exact source_54_2
  · exact source_54_3
  · exact source_54_4
  · exact source_54_5

private theorem source_54 : pack 2 (original .gamma47B 54) = (⟨4722097666266420432918966052671391423866845037404922839040, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 54 =
    (fun b => source_54_data.getD b.val zero) from funext source_54_chunks]
  decide +kernel

theorem orbit_gamma47B_step_54 : checkStep 2 (original .gamma47B) witness_gamma47B 54 = true := by
  unfold checkStep
  rw [source_54]
  decide +kernel

private def source_55_data : Array Row := #[(⟨4722105179844241681042206659239812060760220142572564119552, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_55_0 : sourceChunk .gamma47B 55 0 =
    source_55_data.getD 0 zero := by decide +kernel

private theorem source_55_1 : sourceChunk .gamma47B 55 1 =
    source_55_data.getD 1 zero := by decide +kernel

private theorem source_55_2 : sourceChunk .gamma47B 55 2 =
    source_55_data.getD 2 zero := by decide +kernel

private theorem source_55_3 : sourceChunk .gamma47B 55 3 =
    source_55_data.getD 3 zero := by decide +kernel

private theorem source_55_4 : sourceChunk .gamma47B 55 4 =
    source_55_data.getD 4 zero := by decide +kernel

private theorem source_55_5 : sourceChunk .gamma47B 55 5 =
    source_55_data.getD 5 zero := by decide +kernel

private theorem source_55_chunks (b : Fin 6) : sourceChunk .gamma47B 55 b =
    source_55_data.getD b.val zero := by
  fin_cases b
  · exact source_55_0
  · exact source_55_1
  · exact source_55_2
  · exact source_55_3
  · exact source_55_4
  · exact source_55_5

private theorem source_55 : pack 2 (original .gamma47B 55) = (⟨4722105179844241681042206659239812060760220142572564119552, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 55 =
    (fun b => source_55_data.getD b.val zero) from funext source_55_chunks]
  decide +kernel

theorem orbit_gamma47B_step_55 : checkStep 2 (original .gamma47B) witness_gamma47B 55 = true := by
  unfold checkStep
  rw [source_55]
  decide +kernel

private def source_56_data : Array Row := #[(⟨85220391415547376480099582893327153606496649159005906356215091759677440, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_56_0 : sourceChunk .gamma47B 56 0 =
    source_56_data.getD 0 zero := by decide +kernel

private theorem source_56_1 : sourceChunk .gamma47B 56 1 =
    source_56_data.getD 1 zero := by decide +kernel

private theorem source_56_2 : sourceChunk .gamma47B 56 2 =
    source_56_data.getD 2 zero := by decide +kernel

private theorem source_56_3 : sourceChunk .gamma47B 56 3 =
    source_56_data.getD 3 zero := by decide +kernel

private theorem source_56_4 : sourceChunk .gamma47B 56 4 =
    source_56_data.getD 4 zero := by decide +kernel

private theorem source_56_5 : sourceChunk .gamma47B 56 5 =
    source_56_data.getD 5 zero := by decide +kernel

private theorem source_56_chunks (b : Fin 6) : sourceChunk .gamma47B 56 b =
    source_56_data.getD b.val zero := by
  fin_cases b
  · exact source_56_0
  · exact source_56_1
  · exact source_56_2
  · exact source_56_3
  · exact source_56_4
  · exact source_56_5

private theorem source_56 : pack 2 (original .gamma47B 56) = (⟨85220391415547376480099582893327153606496649159005906356215091759677440, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 56 =
    (fun b => source_56_data.getD b.val zero) from funext source_56_chunks]
  decide +kernel

theorem orbit_gamma47B_step_56 : checkStep 2 (original .gamma47B) witness_gamma47B 56 = true := by
  unfold checkStep
  rw [source_56]
  decide +kernel

private def source_57_data : Array Row := #[(⟨85222978559403420657142212840366328353698472626115492008708661848309760, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_57_0 : sourceChunk .gamma47B 57 0 =
    source_57_data.getD 0 zero := by decide +kernel

private theorem source_57_1 : sourceChunk .gamma47B 57 1 =
    source_57_data.getD 1 zero := by decide +kernel

private theorem source_57_2 : sourceChunk .gamma47B 57 2 =
    source_57_data.getD 2 zero := by decide +kernel

private theorem source_57_3 : sourceChunk .gamma47B 57 3 =
    source_57_data.getD 3 zero := by decide +kernel

private theorem source_57_4 : sourceChunk .gamma47B 57 4 =
    source_57_data.getD 4 zero := by decide +kernel

private theorem source_57_5 : sourceChunk .gamma47B 57 5 =
    source_57_data.getD 5 zero := by decide +kernel

private theorem source_57_chunks (b : Fin 6) : sourceChunk .gamma47B 57 b =
    source_57_data.getD b.val zero := by
  fin_cases b
  · exact source_57_0
  · exact source_57_1
  · exact source_57_2
  · exact source_57_3
  · exact source_57_4
  · exact source_57_5

private theorem source_57 : pack 2 (original .gamma47B 57) = (⟨85222978559403420657142212840366328353698472626115492008708661848309760, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 57 =
    (fun b => source_57_data.getD b.val zero) from funext source_57_chunks]
  decide +kernel

theorem orbit_gamma47B_step_57 : checkStep 2 (original .gamma47B) witness_gamma47B 57 = true := by
  unfold checkStep
  rw [source_57]
  decide +kernel

private def source_58_data : Array Row := #[(⟨129005356322251692370924562163328622477429202928484336533197491143844007234181791744, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_58_0 : sourceChunk .gamma47B 58 0 =
    source_58_data.getD 0 zero := by decide +kernel

private theorem source_58_1 : sourceChunk .gamma47B 58 1 =
    source_58_data.getD 1 zero := by decide +kernel

private theorem source_58_2 : sourceChunk .gamma47B 58 2 =
    source_58_data.getD 2 zero := by decide +kernel

private theorem source_58_3 : sourceChunk .gamma47B 58 3 =
    source_58_data.getD 3 zero := by decide +kernel

private theorem source_58_4 : sourceChunk .gamma47B 58 4 =
    source_58_data.getD 4 zero := by decide +kernel

private theorem source_58_5 : sourceChunk .gamma47B 58 5 =
    source_58_data.getD 5 zero := by decide +kernel

private theorem source_58_chunks (b : Fin 6) : sourceChunk .gamma47B 58 b =
    source_58_data.getD b.val zero := by
  fin_cases b
  · exact source_58_0
  · exact source_58_1
  · exact source_58_2
  · exact source_58_3
  · exact source_58_4
  · exact source_58_5

private theorem source_58 : pack 2 (original .gamma47B 58) = (⟨129005356322251692370924562163328622477429202928484336533197491143844007234181791744, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 58 =
    (fun b => source_58_data.getD b.val zero) from funext source_58_chunks]
  decide +kernel

theorem orbit_gamma47B_step_58 : checkStep 2 (original .gamma47B) witness_gamma47B 58 = true := by
  unfold checkStep
  rw [source_58]
  decide +kernel

private def source_59_data : Array Row := #[(⟨134734748699827226465303809588229180074802127997062035191800529090935654343992410112, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_59_0 : sourceChunk .gamma47B 59 0 =
    source_59_data.getD 0 zero := by decide +kernel

private theorem source_59_1 : sourceChunk .gamma47B 59 1 =
    source_59_data.getD 1 zero := by decide +kernel

private theorem source_59_2 : sourceChunk .gamma47B 59 2 =
    source_59_data.getD 2 zero := by decide +kernel

private theorem source_59_3 : sourceChunk .gamma47B 59 3 =
    source_59_data.getD 3 zero := by decide +kernel

private theorem source_59_4 : sourceChunk .gamma47B 59 4 =
    source_59_data.getD 4 zero := by decide +kernel

private theorem source_59_5 : sourceChunk .gamma47B 59 5 =
    source_59_data.getD 5 zero := by decide +kernel

private theorem source_59_chunks (b : Fin 6) : sourceChunk .gamma47B 59 b =
    source_59_data.getD b.val zero := by
  fin_cases b
  · exact source_59_0
  · exact source_59_1
  · exact source_59_2
  · exact source_59_3
  · exact source_59_4
  · exact source_59_5

private theorem source_59 : pack 2 (original .gamma47B 59) = (⟨134734748699827226465303809588229180074802127997062035191800529090935654343992410112, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 59 =
    (fun b => source_59_data.getD b.val zero) from funext source_59_chunks]
  decide +kernel

theorem orbit_gamma47B_step_59 : checkStep 2 (original .gamma47B) witness_gamma47B 59 = true := by
  unfold checkStep
  rw [source_59]
  decide +kernel

private def source_60_data : Array Row := #[(⟨326806016574476313959184610504491868741411484656439945627878305352392926393557204681493472635518976, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_60_0 : sourceChunk .gamma47B 60 0 =
    source_60_data.getD 0 zero := by decide +kernel

private theorem source_60_1 : sourceChunk .gamma47B 60 1 =
    source_60_data.getD 1 zero := by decide +kernel

private theorem source_60_2 : sourceChunk .gamma47B 60 2 =
    source_60_data.getD 2 zero := by decide +kernel

private theorem source_60_3 : sourceChunk .gamma47B 60 3 =
    source_60_data.getD 3 zero := by decide +kernel

private theorem source_60_4 : sourceChunk .gamma47B 60 4 =
    source_60_data.getD 4 zero := by decide +kernel

private theorem source_60_5 : sourceChunk .gamma47B 60 5 =
    source_60_data.getD 5 zero := by decide +kernel

private theorem source_60_chunks (b : Fin 6) : sourceChunk .gamma47B 60 b =
    source_60_data.getD b.val zero := by
  fin_cases b
  · exact source_60_0
  · exact source_60_1
  · exact source_60_2
  · exact source_60_3
  · exact source_60_4
  · exact source_60_5

private theorem source_60 : pack 2 (original .gamma47B 60) = (⟨326806016574476313959184610504491868741411484656439945627878305352392926393557204681493472635518976, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 60 =
    (fun b => source_60_data.getD b.val zero) from funext source_60_chunks]
  decide +kernel

theorem orbit_gamma47B_step_60 : checkStep 2 (original .gamma47B) witness_gamma47B 60 = true := by
  unfold checkStep
  rw [source_60]
  decide +kernel

private def source_61_data : Array Row := #[(⟨328016635124778733025452003390345920612839323792797114379395426810412724268412554211344817095442432, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_61_0 : sourceChunk .gamma47B 61 0 =
    source_61_data.getD 0 zero := by decide +kernel

private theorem source_61_1 : sourceChunk .gamma47B 61 1 =
    source_61_data.getD 1 zero := by decide +kernel

private theorem source_61_2 : sourceChunk .gamma47B 61 2 =
    source_61_data.getD 2 zero := by decide +kernel

private theorem source_61_3 : sourceChunk .gamma47B 61 3 =
    source_61_data.getD 3 zero := by decide +kernel

private theorem source_61_4 : sourceChunk .gamma47B 61 4 =
    source_61_data.getD 4 zero := by decide +kernel

private theorem source_61_5 : sourceChunk .gamma47B 61 5 =
    source_61_data.getD 5 zero := by decide +kernel

private theorem source_61_chunks (b : Fin 6) : sourceChunk .gamma47B 61 b =
    source_61_data.getD b.val zero := by
  fin_cases b
  · exact source_61_0
  · exact source_61_1
  · exact source_61_2
  · exact source_61_3
  · exact source_61_4
  · exact source_61_5

private theorem source_61 : pack 2 (original .gamma47B 61) = (⟨328016635124778733025452003390345920612839323792797114379395426810412724268412554211344817095442432, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 61 =
    (fun b => source_61_data.getD b.val zero) from funext source_61_chunks]
  decide +kernel

theorem orbit_gamma47B_step_61 : checkStep 2 (original .gamma47B) witness_gamma47B 61 = true := by
  unfold checkStep
  rw [source_61]
  decide +kernel

private def source_62_data : Array Row := #[(⟨51104286625375851063672605812788318374341156021435332325440299636647000540664879336905580426783304873974157017088, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_62_0 : sourceChunk .gamma47B 62 0 =
    source_62_data.getD 0 zero := by decide +kernel

private theorem source_62_1 : sourceChunk .gamma47B 62 1 =
    source_62_data.getD 1 zero := by decide +kernel

private theorem source_62_2 : sourceChunk .gamma47B 62 2 =
    source_62_data.getD 2 zero := by decide +kernel

private theorem source_62_3 : sourceChunk .gamma47B 62 3 =
    source_62_data.getD 3 zero := by decide +kernel

private theorem source_62_4 : sourceChunk .gamma47B 62 4 =
    source_62_data.getD 4 zero := by decide +kernel

private theorem source_62_5 : sourceChunk .gamma47B 62 5 =
    source_62_data.getD 5 zero := by decide +kernel

private theorem source_62_chunks (b : Fin 6) : sourceChunk .gamma47B 62 b =
    source_62_data.getD b.val zero := by
  fin_cases b
  · exact source_62_0
  · exact source_62_1
  · exact source_62_2
  · exact source_62_3
  · exact source_62_4
  · exact source_62_5

private theorem source_62 : pack 2 (original .gamma47B 62) = (⟨51104286625375851063672605812788318374341156021435332325440299636647000540664879336905580426783304873974157017088, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 62 =
    (fun b => source_62_data.getD b.val zero) from funext source_62_chunks]
  decide +kernel

theorem orbit_gamma47B_step_62 : checkStep 2 (original .gamma47B) witness_gamma47B 62 = true := by
  unfold checkStep
  rw [source_62]
  decide +kernel

private def source_63_data : Array Row := #[(⟨51295114860003448948927164527908688557516889657603798049210113882333217917475946019740748028545541875598996013056, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_63_0 : sourceChunk .gamma47B 63 0 =
    source_63_data.getD 0 zero := by decide +kernel

private theorem source_63_1 : sourceChunk .gamma47B 63 1 =
    source_63_data.getD 1 zero := by decide +kernel

private theorem source_63_2 : sourceChunk .gamma47B 63 2 =
    source_63_data.getD 2 zero := by decide +kernel

private theorem source_63_3 : sourceChunk .gamma47B 63 3 =
    source_63_data.getD 3 zero := by decide +kernel

private theorem source_63_4 : sourceChunk .gamma47B 63 4 =
    source_63_data.getD 4 zero := by decide +kernel

private theorem source_63_5 : sourceChunk .gamma47B 63 5 =
    source_63_data.getD 5 zero := by decide +kernel

private theorem source_63_chunks (b : Fin 6) : sourceChunk .gamma47B 63 b =
    source_63_data.getD b.val zero := by
  fin_cases b
  · exact source_63_0
  · exact source_63_1
  · exact source_63_2
  · exact source_63_3
  · exact source_63_4
  · exact source_63_5

private theorem source_63 : pack 2 (original .gamma47B 63) = (⟨51295114860003448948927164527908688557516889657603798049210113882333217917475946019740748028545541875598996013056, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 63 =
    (fun b => source_63_data.getD b.val zero) from funext source_63_chunks]
  decide +kernel

theorem orbit_gamma47B_step_63 : checkStep 2 (original .gamma47B) witness_gamma47B 63 = true := by
  unfold checkStep
  rw [source_63]
  decide +kernel

private def source_64_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨5754000382685268862009367959777456631110255708149636622757321902773577154442557696798761645172763317287214637968863683186264113152, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_64_0 : sourceChunk .gamma47B 64 0 =
    source_64_data.getD 0 zero := by decide +kernel

private theorem source_64_1 : sourceChunk .gamma47B 64 1 =
    source_64_data.getD 1 zero := by decide +kernel

private theorem source_64_2 : sourceChunk .gamma47B 64 2 =
    source_64_data.getD 2 zero := by decide +kernel

private theorem source_64_3 : sourceChunk .gamma47B 64 3 =
    source_64_data.getD 3 zero := by decide +kernel

private theorem source_64_4 : sourceChunk .gamma47B 64 4 =
    source_64_data.getD 4 zero := by decide +kernel

private theorem source_64_5 : sourceChunk .gamma47B 64 5 =
    source_64_data.getD 5 zero := by decide +kernel

private theorem source_64_chunks (b : Fin 6) : sourceChunk .gamma47B 64 b =
    source_64_data.getD b.val zero := by
  fin_cases b
  · exact source_64_0
  · exact source_64_1
  · exact source_64_2
  · exact source_64_3
  · exact source_64_4
  · exact source_64_5

private theorem source_64 : pack 2 (original .gamma47B 64) = (⟨5754000382685268862009367959777456631110255708149636622757321902773577154442557696798761645172763317287214637968863683186264113152, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 64 =
    (fun b => source_64_data.getD b.val zero) from funext source_64_chunks]
  decide +kernel

theorem orbit_gamma47B_step_64 : checkStep 2 (original .gamma47B) witness_gamma47B 64 = true := by
  unfold checkStep
  rw [source_64]
  decide +kernel

private def source_65_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨5754019277000692070828953043796677066090514902577228720074163366094530062722060746993999241220204357194867509319591041253379145728, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_65_0 : sourceChunk .gamma47B 65 0 =
    source_65_data.getD 0 zero := by decide +kernel

private theorem source_65_1 : sourceChunk .gamma47B 65 1 =
    source_65_data.getD 1 zero := by decide +kernel

private theorem source_65_2 : sourceChunk .gamma47B 65 2 =
    source_65_data.getD 2 zero := by decide +kernel

private theorem source_65_3 : sourceChunk .gamma47B 65 3 =
    source_65_data.getD 3 zero := by decide +kernel

private theorem source_65_4 : sourceChunk .gamma47B 65 4 =
    source_65_data.getD 4 zero := by decide +kernel

private theorem source_65_5 : sourceChunk .gamma47B 65 5 =
    source_65_data.getD 5 zero := by decide +kernel

private theorem source_65_chunks (b : Fin 6) : sourceChunk .gamma47B 65 b =
    source_65_data.getD b.val zero := by
  fin_cases b
  · exact source_65_0
  · exact source_65_1
  · exact source_65_2
  · exact source_65_3
  · exact source_65_4
  · exact source_65_5

private theorem source_65 : pack 2 (original .gamma47B 65) = (⟨5754019277000692070828953043796677066090514902577228720074163366094530062722060746993999241220204357194867509319591041253379145728, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 65 =
    (fun b => source_65_data.getD b.val zero) from funext source_65_chunks]
  decide +kernel

theorem orbit_gamma47B_step_65 : checkStep 2 (original .gamma47B) witness_gamma47B 65 = true := by
  unfold checkStep
  rw [source_65]
  decide +kernel

private def source_66_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨52635683414608806972442536342359151144339751430312314795093776423770829855571934401031481703800153356008155927705121392432477393324656711172096, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_66_0 : sourceChunk .gamma47B 66 0 =
    source_66_data.getD 0 zero := by decide +kernel

private theorem source_66_1 : sourceChunk .gamma47B 66 1 =
    source_66_data.getD 1 zero := by decide +kernel

private theorem source_66_2 : sourceChunk .gamma47B 66 2 =
    source_66_data.getD 2 zero := by decide +kernel

private theorem source_66_3 : sourceChunk .gamma47B 66 3 =
    source_66_data.getD 3 zero := by decide +kernel

private theorem source_66_4 : sourceChunk .gamma47B 66 4 =
    source_66_data.getD 4 zero := by decide +kernel

private theorem source_66_5 : sourceChunk .gamma47B 66 5 =
    source_66_data.getD 5 zero := by decide +kernel

private theorem source_66_chunks (b : Fin 6) : sourceChunk .gamma47B 66 b =
    source_66_data.getD b.val zero := by
  fin_cases b
  · exact source_66_0
  · exact source_66_1
  · exact source_66_2
  · exact source_66_3
  · exact source_66_4
  · exact source_66_5

private theorem source_66 : pack 2 (original .gamma47B 66) = (⟨52635683414608806972442536342359151144339751430312314795093776423770829855571934401031481703800153356008155927705121392432477393324656711172096, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 66 =
    (fun b => source_66_data.getD b.val zero) from funext source_66_chunks]
  decide +kernel

theorem orbit_gamma47B_step_66 : checkStep 2 (original .gamma47B) witness_gamma47B 66 = true := by
  unfold checkStep
  rw [source_66]
  decide +kernel

private def source_67_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨52652209544232076176710155981911782564654864180092451971198174813978896101802443493513976258952894823202251598120789236030271412065073367089152, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_67_0 : sourceChunk .gamma47B 67 0 =
    source_67_data.getD 0 zero := by decide +kernel

private theorem source_67_1 : sourceChunk .gamma47B 67 1 =
    source_67_data.getD 1 zero := by decide +kernel

private theorem source_67_2 : sourceChunk .gamma47B 67 2 =
    source_67_data.getD 2 zero := by decide +kernel

private theorem source_67_3 : sourceChunk .gamma47B 67 3 =
    source_67_data.getD 3 zero := by decide +kernel

private theorem source_67_4 : sourceChunk .gamma47B 67 4 =
    source_67_data.getD 4 zero := by decide +kernel

private theorem source_67_5 : sourceChunk .gamma47B 67 5 =
    source_67_data.getD 5 zero := by decide +kernel

private theorem source_67_chunks (b : Fin 6) : sourceChunk .gamma47B 67 b =
    source_67_data.getD b.val zero := by
  fin_cases b
  · exact source_67_0
  · exact source_67_1
  · exact source_67_2
  · exact source_67_3
  · exact source_67_4
  · exact source_67_5

private theorem source_67 : pack 2 (original .gamma47B 67) = (⟨52652209544232076176710155981911782564654864180092451971198174813978896101802443493513976258952894823202251598120789236030271412065073367089152, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 67 =
    (fun b => source_67_data.getD b.val zero) from funext source_67_chunks]
  decide +kernel

theorem orbit_gamma47B_step_67 : checkStep 2 (original .gamma47B) witness_gamma47B 67 = true := by
  unfold checkStep
  rw [source_67]
  decide +kernel

private def source_68_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨441291182398943674493255090917017833734419140833925609598969840931118898878201490121319192993155925368091129637627854201356496321238714074858641301640142913536, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_68_0 : sourceChunk .gamma47B 68 0 =
    source_68_data.getD 0 zero := by decide +kernel

private theorem source_68_1 : sourceChunk .gamma47B 68 1 =
    source_68_data.getD 1 zero := by decide +kernel

private theorem source_68_2 : sourceChunk .gamma47B 68 2 =
    source_68_data.getD 2 zero := by decide +kernel

private theorem source_68_3 : sourceChunk .gamma47B 68 3 =
    source_68_data.getD 3 zero := by decide +kernel

private theorem source_68_4 : sourceChunk .gamma47B 68 4 =
    source_68_data.getD 4 zero := by decide +kernel

private theorem source_68_5 : sourceChunk .gamma47B 68 5 =
    source_68_data.getD 5 zero := by decide +kernel

private theorem source_68_chunks (b : Fin 6) : sourceChunk .gamma47B 68 b =
    source_68_data.getD b.val zero := by
  fin_cases b
  · exact source_68_0
  · exact source_68_1
  · exact source_68_2
  · exact source_68_3
  · exact source_68_4
  · exact source_68_5

private theorem source_68 : pack 2 (original .gamma47B 68) = (⟨441291182398943674493255090917017833734419140833925609598969840931118898878201490121319192993155925368091129637627854201356496321238714074858641301640142913536, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 68 =
    (fun b => source_68_data.getD b.val zero) from funext source_68_chunks]
  decide +kernel

theorem orbit_gamma47B_step_68 : checkStep 2 (original .gamma47B) witness_gamma47B 68 = true := by
  unfold checkStep
  rw [source_68]
  decide +kernel

private def source_69_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨441298939720180673213985215398057426848544279654186181671492005169639675840883043900298683085072962597307436684141944435200380075659375602674995880848533749760, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_69_0 : sourceChunk .gamma47B 69 0 =
    source_69_data.getD 0 zero := by decide +kernel

private theorem source_69_1 : sourceChunk .gamma47B 69 1 =
    source_69_data.getD 1 zero := by decide +kernel

private theorem source_69_2 : sourceChunk .gamma47B 69 2 =
    source_69_data.getD 2 zero := by decide +kernel

private theorem source_69_3 : sourceChunk .gamma47B 69 3 =
    source_69_data.getD 3 zero := by decide +kernel

private theorem source_69_4 : sourceChunk .gamma47B 69 4 =
    source_69_data.getD 4 zero := by decide +kernel

private theorem source_69_5 : sourceChunk .gamma47B 69 5 =
    source_69_data.getD 5 zero := by decide +kernel

private theorem source_69_chunks (b : Fin 6) : sourceChunk .gamma47B 69 b =
    source_69_data.getD b.val zero := by
  fin_cases b
  · exact source_69_0
  · exact source_69_1
  · exact source_69_2
  · exact source_69_3
  · exact source_69_4
  · exact source_69_5

private theorem source_69 : pack 2 (original .gamma47B 69) = (⟨441298939720180673213985215398057426848544279654186181671492005169639675840883043900298683085072962597307436684141944435200380075659375602674995880848533749760, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 69 =
    (fun b => source_69_data.getD b.val zero) from funext source_69_chunks]
  decide +kernel

theorem orbit_gamma47B_step_69 : checkStep 2 (original .gamma47B) witness_gamma47B 69 = true := by
  unfold checkStep
  rw [source_69]
  decide +kernel

private def source_70_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3536202792744044339538273434373318609871723900674195589473231258496495563249303855362597621710054307344000156355796080328268596214494541593065737342247836653105673454747648, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_70_0 : sourceChunk .gamma47B 70 0 =
    source_70_data.getD 0 zero := by decide +kernel

private theorem source_70_1 : sourceChunk .gamma47B 70 1 =
    source_70_data.getD 1 zero := by decide +kernel

private theorem source_70_2 : sourceChunk .gamma47B 70 2 =
    source_70_data.getD 2 zero := by decide +kernel

private theorem source_70_3 : sourceChunk .gamma47B 70 3 =
    source_70_data.getD 3 zero := by decide +kernel

private theorem source_70_4 : sourceChunk .gamma47B 70 4 =
    source_70_data.getD 4 zero := by decide +kernel

private theorem source_70_5 : sourceChunk .gamma47B 70 5 =
    source_70_data.getD 5 zero := by decide +kernel

private theorem source_70_chunks (b : Fin 6) : sourceChunk .gamma47B 70 b =
    source_70_data.getD b.val zero := by
  fin_cases b
  · exact source_70_0
  · exact source_70_1
  · exact source_70_2
  · exact source_70_3
  · exact source_70_4
  · exact source_70_5

private theorem source_70 : pack 2 (original .gamma47B 70) = (⟨3536202792744044339538273434373318609871723900674195589473231258496495563249303855362597621710054307344000156355796080328268596214494541593065737342247836653105673454747648, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 70 =
    (fun b => source_70_data.getD b.val zero) from funext source_70_chunks]
  decide +kernel

theorem orbit_gamma47B_step_70 : checkStep 2 (original .gamma47B) witness_gamma47B 70 = true := by
  unfold checkStep
  rw [source_70]
  decide +kernel

private def source_71_data : Array Row := #[(⟨0, 0⟩ : Row), (⟨3536462159836736215773641329303622256866497252212711328844703521609817599732174282486210078569868977818939588924228837910913964902627549209680294861302831286633928564146176, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row), (⟨0, 0⟩ : Row)]

private theorem source_71_0 : sourceChunk .gamma47B 71 0 =
    source_71_data.getD 0 zero := by decide +kernel

private theorem source_71_1 : sourceChunk .gamma47B 71 1 =
    source_71_data.getD 1 zero := by decide +kernel

private theorem source_71_2 : sourceChunk .gamma47B 71 2 =
    source_71_data.getD 2 zero := by decide +kernel

private theorem source_71_3 : sourceChunk .gamma47B 71 3 =
    source_71_data.getD 3 zero := by decide +kernel

private theorem source_71_4 : sourceChunk .gamma47B 71 4 =
    source_71_data.getD 4 zero := by decide +kernel

private theorem source_71_5 : sourceChunk .gamma47B 71 5 =
    source_71_data.getD 5 zero := by decide +kernel

private theorem source_71_chunks (b : Fin 6) : sourceChunk .gamma47B 71 b =
    source_71_data.getD b.val zero := by
  fin_cases b
  · exact source_71_0
  · exact source_71_1
  · exact source_71_2
  · exact source_71_3
  · exact source_71_4
  · exact source_71_5

private theorem source_71 : pack 2 (original .gamma47B 71) = (⟨3536462159836736215773641329303622256866497252212711328844703521609817599732174282486210078569868977818939588924228837910913964902627549209680294861302831286633928564146176, 0⟩ : Row) := by
  rw [pack_original_chunks, show sourceChunk .gamma47B 71 =
    (fun b => source_71_data.getD b.val zero) from funext source_71_chunks]
  decide +kernel

theorem orbit_gamma47B_step_71 : checkStep 2 (original .gamma47B) witness_gamma47B 71 = true := by
  unfold checkStep
  rw [source_71]
  decide +kernel

end Brent.Paper2.Orbit
