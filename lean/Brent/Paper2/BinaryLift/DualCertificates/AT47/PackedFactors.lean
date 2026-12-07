import Brent.Paper2.BinaryLift.PackedDualCertificate

/-! Compact factor words, bound to the original integer point by kernel decisions. -/
namespace Brent.Paper2.BinaryLift.DualCertificates.AT47
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def factorWords : Array Nat := #[
  0x0004, 0x0100, 0x0013, 0x0064, 0x0890, 0x0018, 0x0054, 0x0405, 0x0014, 0x0044, 0x0d95, 0x0010, 0x0001, 0x0001, 0x0105, 0x0101,
  0x039b, 0x0100, 0x0501, 0x0302, 0x0102, 0x0367, 0x0090, 0x0008, 0x3002, 0x0045, 0x1004, 0x6002, 0x0320, 0x1002, 0x2002, 0x0375,
  0x1000, 0x3057, 0x0005, 0x0004, 0x6507, 0x0300, 0x0002, 0x1000, 0x3046, 0x5400, 0x9008, 0x3002, 0x7602, 0x8008, 0x7402, 0x7420,
  0x0301, 0x0098, 0x0108, 0x9a08, 0x3000, 0xa602, 0x0a08, 0x3020, 0xab02, 0x0808, 0xb820, 0x8b20, 0x0020, 0x58c0, 0x8090, 0x00a8,
  0x5040, 0xc0d4, 0xc008, 0x5400, 0x7064, 0xc058, 0x0400, 0x0064, 0x4828, 0x5820, 0x8020, 0x0400, 0x9a02, 0x0320, 0x0088, 0xd048,
  0x84d0, 0x0098, 0x9008, 0x0cd8, 0x6a08, 0x0020, 0xa002, 0xc0a8, 0x5000, 0xc064, 0x0008, 0x1000, 0x7bdf, 0x0c08, 0x9800, 0x0ba8,
  0x1110, 0x000e, 0x0400, 0x30a8, 0x0040, 0xc004, 0x8880, 0xe000, 0x8420, 0x0c68, 0x0800, 0x00a8, 0x4440, 0x0e00, 0x0020, 0x2220,
  0x00e0, 0x8000, 0x0002, 0x0010, 0x1009, 0x0c98, 0x9000, 0x0ca8, 0x4000, 0x5620, 0x3020, 0x0010, 0x940c, 0x0450, 0x0398, 0x0008,
  0x0c08, 0x1288, 0x3048, 0x8400, 0x0200, 0x30a8, 0x8900, 0x8418, 0x9402, 0x0420, 0x9508, 0x0002, 0x0602
]

private def factorMask (s : Term47) (m : Mode) : Nat :=
  factorWords.getD (3*s.val + (match m with | .u => 0 | .v => 1 | .w => 2)) 0

def packedPoint : Decomposition Int Vertex Term47 := maskedPoint factorMask

private theorem factor_u_00 : ∀ a : Fin 16,
    packedPoint.u 0 (entryNumber.symm a) =
      (binaryInt .at47).u 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_01 : ∀ a : Fin 16,
    packedPoint.u 1 (entryNumber.symm a) =
      (binaryInt .at47).u 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_02 : ∀ a : Fin 16,
    packedPoint.u 2 (entryNumber.symm a) =
      (binaryInt .at47).u 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_03 : ∀ a : Fin 16,
    packedPoint.u 3 (entryNumber.symm a) =
      (binaryInt .at47).u 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_04 : ∀ a : Fin 16,
    packedPoint.u 4 (entryNumber.symm a) =
      (binaryInt .at47).u 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_05 : ∀ a : Fin 16,
    packedPoint.u 5 (entryNumber.symm a) =
      (binaryInt .at47).u 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_06 : ∀ a : Fin 16,
    packedPoint.u 6 (entryNumber.symm a) =
      (binaryInt .at47).u 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_07 : ∀ a : Fin 16,
    packedPoint.u 7 (entryNumber.symm a) =
      (binaryInt .at47).u 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_08 : ∀ a : Fin 16,
    packedPoint.u 8 (entryNumber.symm a) =
      (binaryInt .at47).u 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_09 : ∀ a : Fin 16,
    packedPoint.u 9 (entryNumber.symm a) =
      (binaryInt .at47).u 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_10 : ∀ a : Fin 16,
    packedPoint.u 10 (entryNumber.symm a) =
      (binaryInt .at47).u 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_11 : ∀ a : Fin 16,
    packedPoint.u 11 (entryNumber.symm a) =
      (binaryInt .at47).u 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_12 : ∀ a : Fin 16,
    packedPoint.u 12 (entryNumber.symm a) =
      (binaryInt .at47).u 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_13 : ∀ a : Fin 16,
    packedPoint.u 13 (entryNumber.symm a) =
      (binaryInt .at47).u 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_14 : ∀ a : Fin 16,
    packedPoint.u 14 (entryNumber.symm a) =
      (binaryInt .at47).u 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_15 : ∀ a : Fin 16,
    packedPoint.u 15 (entryNumber.symm a) =
      (binaryInt .at47).u 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_16 : ∀ a : Fin 16,
    packedPoint.u 16 (entryNumber.symm a) =
      (binaryInt .at47).u 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_17 : ∀ a : Fin 16,
    packedPoint.u 17 (entryNumber.symm a) =
      (binaryInt .at47).u 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_18 : ∀ a : Fin 16,
    packedPoint.u 18 (entryNumber.symm a) =
      (binaryInt .at47).u 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_19 : ∀ a : Fin 16,
    packedPoint.u 19 (entryNumber.symm a) =
      (binaryInt .at47).u 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_20 : ∀ a : Fin 16,
    packedPoint.u 20 (entryNumber.symm a) =
      (binaryInt .at47).u 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_21 : ∀ a : Fin 16,
    packedPoint.u 21 (entryNumber.symm a) =
      (binaryInt .at47).u 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_22 : ∀ a : Fin 16,
    packedPoint.u 22 (entryNumber.symm a) =
      (binaryInt .at47).u 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_23 : ∀ a : Fin 16,
    packedPoint.u 23 (entryNumber.symm a) =
      (binaryInt .at47).u 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_24 : ∀ a : Fin 16,
    packedPoint.u 24 (entryNumber.symm a) =
      (binaryInt .at47).u 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_25 : ∀ a : Fin 16,
    packedPoint.u 25 (entryNumber.symm a) =
      (binaryInt .at47).u 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_26 : ∀ a : Fin 16,
    packedPoint.u 26 (entryNumber.symm a) =
      (binaryInt .at47).u 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_27 : ∀ a : Fin 16,
    packedPoint.u 27 (entryNumber.symm a) =
      (binaryInt .at47).u 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_28 : ∀ a : Fin 16,
    packedPoint.u 28 (entryNumber.symm a) =
      (binaryInt .at47).u 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_29 : ∀ a : Fin 16,
    packedPoint.u 29 (entryNumber.symm a) =
      (binaryInt .at47).u 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_30 : ∀ a : Fin 16,
    packedPoint.u 30 (entryNumber.symm a) =
      (binaryInt .at47).u 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_31 : ∀ a : Fin 16,
    packedPoint.u 31 (entryNumber.symm a) =
      (binaryInt .at47).u 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_32 : ∀ a : Fin 16,
    packedPoint.u 32 (entryNumber.symm a) =
      (binaryInt .at47).u 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_33 : ∀ a : Fin 16,
    packedPoint.u 33 (entryNumber.symm a) =
      (binaryInt .at47).u 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_34 : ∀ a : Fin 16,
    packedPoint.u 34 (entryNumber.symm a) =
      (binaryInt .at47).u 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_35 : ∀ a : Fin 16,
    packedPoint.u 35 (entryNumber.symm a) =
      (binaryInt .at47).u 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_36 : ∀ a : Fin 16,
    packedPoint.u 36 (entryNumber.symm a) =
      (binaryInt .at47).u 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_37 : ∀ a : Fin 16,
    packedPoint.u 37 (entryNumber.symm a) =
      (binaryInt .at47).u 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_38 : ∀ a : Fin 16,
    packedPoint.u 38 (entryNumber.symm a) =
      (binaryInt .at47).u 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_39 : ∀ a : Fin 16,
    packedPoint.u 39 (entryNumber.symm a) =
      (binaryInt .at47).u 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_40 : ∀ a : Fin 16,
    packedPoint.u 40 (entryNumber.symm a) =
      (binaryInt .at47).u 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_41 : ∀ a : Fin 16,
    packedPoint.u 41 (entryNumber.symm a) =
      (binaryInt .at47).u 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_42 : ∀ a : Fin 16,
    packedPoint.u 42 (entryNumber.symm a) =
      (binaryInt .at47).u 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_43 : ∀ a : Fin 16,
    packedPoint.u 43 (entryNumber.symm a) =
      (binaryInt .at47).u 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_44 : ∀ a : Fin 16,
    packedPoint.u 44 (entryNumber.symm a) =
      (binaryInt .at47).u 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_45 : ∀ a : Fin 16,
    packedPoint.u 45 (entryNumber.symm a) =
      (binaryInt .at47).u 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_46 : ∀ a : Fin 16,
    packedPoint.u 46 (entryNumber.symm a) =
      (binaryInt .at47).u 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_eq : packedPoint.u = (binaryInt .at47).u := by
  funext s a
  obtain ⟨j, rfl⟩ := entryNumber.symm.surjective a
  fin_cases s
  · exact factor_u_00 j
  · exact factor_u_01 j
  · exact factor_u_02 j
  · exact factor_u_03 j
  · exact factor_u_04 j
  · exact factor_u_05 j
  · exact factor_u_06 j
  · exact factor_u_07 j
  · exact factor_u_08 j
  · exact factor_u_09 j
  · exact factor_u_10 j
  · exact factor_u_11 j
  · exact factor_u_12 j
  · exact factor_u_13 j
  · exact factor_u_14 j
  · exact factor_u_15 j
  · exact factor_u_16 j
  · exact factor_u_17 j
  · exact factor_u_18 j
  · exact factor_u_19 j
  · exact factor_u_20 j
  · exact factor_u_21 j
  · exact factor_u_22 j
  · exact factor_u_23 j
  · exact factor_u_24 j
  · exact factor_u_25 j
  · exact factor_u_26 j
  · exact factor_u_27 j
  · exact factor_u_28 j
  · exact factor_u_29 j
  · exact factor_u_30 j
  · exact factor_u_31 j
  · exact factor_u_32 j
  · exact factor_u_33 j
  · exact factor_u_34 j
  · exact factor_u_35 j
  · exact factor_u_36 j
  · exact factor_u_37 j
  · exact factor_u_38 j
  · exact factor_u_39 j
  · exact factor_u_40 j
  · exact factor_u_41 j
  · exact factor_u_42 j
  · exact factor_u_43 j
  · exact factor_u_44 j
  · exact factor_u_45 j
  · exact factor_u_46 j

private theorem factor_v_00 : ∀ a : Fin 16,
    packedPoint.v 0 (entryNumber.symm a) =
      (binaryInt .at47).v 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_01 : ∀ a : Fin 16,
    packedPoint.v 1 (entryNumber.symm a) =
      (binaryInt .at47).v 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_02 : ∀ a : Fin 16,
    packedPoint.v 2 (entryNumber.symm a) =
      (binaryInt .at47).v 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_03 : ∀ a : Fin 16,
    packedPoint.v 3 (entryNumber.symm a) =
      (binaryInt .at47).v 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_04 : ∀ a : Fin 16,
    packedPoint.v 4 (entryNumber.symm a) =
      (binaryInt .at47).v 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_05 : ∀ a : Fin 16,
    packedPoint.v 5 (entryNumber.symm a) =
      (binaryInt .at47).v 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_06 : ∀ a : Fin 16,
    packedPoint.v 6 (entryNumber.symm a) =
      (binaryInt .at47).v 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_07 : ∀ a : Fin 16,
    packedPoint.v 7 (entryNumber.symm a) =
      (binaryInt .at47).v 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_08 : ∀ a : Fin 16,
    packedPoint.v 8 (entryNumber.symm a) =
      (binaryInt .at47).v 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_09 : ∀ a : Fin 16,
    packedPoint.v 9 (entryNumber.symm a) =
      (binaryInt .at47).v 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_10 : ∀ a : Fin 16,
    packedPoint.v 10 (entryNumber.symm a) =
      (binaryInt .at47).v 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_11 : ∀ a : Fin 16,
    packedPoint.v 11 (entryNumber.symm a) =
      (binaryInt .at47).v 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_12 : ∀ a : Fin 16,
    packedPoint.v 12 (entryNumber.symm a) =
      (binaryInt .at47).v 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_13 : ∀ a : Fin 16,
    packedPoint.v 13 (entryNumber.symm a) =
      (binaryInt .at47).v 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_14 : ∀ a : Fin 16,
    packedPoint.v 14 (entryNumber.symm a) =
      (binaryInt .at47).v 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_15 : ∀ a : Fin 16,
    packedPoint.v 15 (entryNumber.symm a) =
      (binaryInt .at47).v 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_16 : ∀ a : Fin 16,
    packedPoint.v 16 (entryNumber.symm a) =
      (binaryInt .at47).v 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_17 : ∀ a : Fin 16,
    packedPoint.v 17 (entryNumber.symm a) =
      (binaryInt .at47).v 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_18 : ∀ a : Fin 16,
    packedPoint.v 18 (entryNumber.symm a) =
      (binaryInt .at47).v 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_19 : ∀ a : Fin 16,
    packedPoint.v 19 (entryNumber.symm a) =
      (binaryInt .at47).v 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_20 : ∀ a : Fin 16,
    packedPoint.v 20 (entryNumber.symm a) =
      (binaryInt .at47).v 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_21 : ∀ a : Fin 16,
    packedPoint.v 21 (entryNumber.symm a) =
      (binaryInt .at47).v 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_22 : ∀ a : Fin 16,
    packedPoint.v 22 (entryNumber.symm a) =
      (binaryInt .at47).v 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_23 : ∀ a : Fin 16,
    packedPoint.v 23 (entryNumber.symm a) =
      (binaryInt .at47).v 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_24 : ∀ a : Fin 16,
    packedPoint.v 24 (entryNumber.symm a) =
      (binaryInt .at47).v 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_25 : ∀ a : Fin 16,
    packedPoint.v 25 (entryNumber.symm a) =
      (binaryInt .at47).v 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_26 : ∀ a : Fin 16,
    packedPoint.v 26 (entryNumber.symm a) =
      (binaryInt .at47).v 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_27 : ∀ a : Fin 16,
    packedPoint.v 27 (entryNumber.symm a) =
      (binaryInt .at47).v 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_28 : ∀ a : Fin 16,
    packedPoint.v 28 (entryNumber.symm a) =
      (binaryInt .at47).v 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_29 : ∀ a : Fin 16,
    packedPoint.v 29 (entryNumber.symm a) =
      (binaryInt .at47).v 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_30 : ∀ a : Fin 16,
    packedPoint.v 30 (entryNumber.symm a) =
      (binaryInt .at47).v 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_31 : ∀ a : Fin 16,
    packedPoint.v 31 (entryNumber.symm a) =
      (binaryInt .at47).v 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_32 : ∀ a : Fin 16,
    packedPoint.v 32 (entryNumber.symm a) =
      (binaryInt .at47).v 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_33 : ∀ a : Fin 16,
    packedPoint.v 33 (entryNumber.symm a) =
      (binaryInt .at47).v 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_34 : ∀ a : Fin 16,
    packedPoint.v 34 (entryNumber.symm a) =
      (binaryInt .at47).v 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_35 : ∀ a : Fin 16,
    packedPoint.v 35 (entryNumber.symm a) =
      (binaryInt .at47).v 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_36 : ∀ a : Fin 16,
    packedPoint.v 36 (entryNumber.symm a) =
      (binaryInt .at47).v 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_37 : ∀ a : Fin 16,
    packedPoint.v 37 (entryNumber.symm a) =
      (binaryInt .at47).v 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_38 : ∀ a : Fin 16,
    packedPoint.v 38 (entryNumber.symm a) =
      (binaryInt .at47).v 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_39 : ∀ a : Fin 16,
    packedPoint.v 39 (entryNumber.symm a) =
      (binaryInt .at47).v 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_40 : ∀ a : Fin 16,
    packedPoint.v 40 (entryNumber.symm a) =
      (binaryInt .at47).v 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_41 : ∀ a : Fin 16,
    packedPoint.v 41 (entryNumber.symm a) =
      (binaryInt .at47).v 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_42 : ∀ a : Fin 16,
    packedPoint.v 42 (entryNumber.symm a) =
      (binaryInt .at47).v 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_43 : ∀ a : Fin 16,
    packedPoint.v 43 (entryNumber.symm a) =
      (binaryInt .at47).v 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_44 : ∀ a : Fin 16,
    packedPoint.v 44 (entryNumber.symm a) =
      (binaryInt .at47).v 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_45 : ∀ a : Fin 16,
    packedPoint.v 45 (entryNumber.symm a) =
      (binaryInt .at47).v 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_46 : ∀ a : Fin 16,
    packedPoint.v 46 (entryNumber.symm a) =
      (binaryInt .at47).v 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_eq : packedPoint.v = (binaryInt .at47).v := by
  funext s a
  obtain ⟨j, rfl⟩ := entryNumber.symm.surjective a
  fin_cases s
  · exact factor_v_00 j
  · exact factor_v_01 j
  · exact factor_v_02 j
  · exact factor_v_03 j
  · exact factor_v_04 j
  · exact factor_v_05 j
  · exact factor_v_06 j
  · exact factor_v_07 j
  · exact factor_v_08 j
  · exact factor_v_09 j
  · exact factor_v_10 j
  · exact factor_v_11 j
  · exact factor_v_12 j
  · exact factor_v_13 j
  · exact factor_v_14 j
  · exact factor_v_15 j
  · exact factor_v_16 j
  · exact factor_v_17 j
  · exact factor_v_18 j
  · exact factor_v_19 j
  · exact factor_v_20 j
  · exact factor_v_21 j
  · exact factor_v_22 j
  · exact factor_v_23 j
  · exact factor_v_24 j
  · exact factor_v_25 j
  · exact factor_v_26 j
  · exact factor_v_27 j
  · exact factor_v_28 j
  · exact factor_v_29 j
  · exact factor_v_30 j
  · exact factor_v_31 j
  · exact factor_v_32 j
  · exact factor_v_33 j
  · exact factor_v_34 j
  · exact factor_v_35 j
  · exact factor_v_36 j
  · exact factor_v_37 j
  · exact factor_v_38 j
  · exact factor_v_39 j
  · exact factor_v_40 j
  · exact factor_v_41 j
  · exact factor_v_42 j
  · exact factor_v_43 j
  · exact factor_v_44 j
  · exact factor_v_45 j
  · exact factor_v_46 j

private theorem factor_w_00 : ∀ a : Fin 16,
    packedPoint.w 0 (entryNumber.symm a) =
      (binaryInt .at47).w 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_01 : ∀ a : Fin 16,
    packedPoint.w 1 (entryNumber.symm a) =
      (binaryInt .at47).w 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_02 : ∀ a : Fin 16,
    packedPoint.w 2 (entryNumber.symm a) =
      (binaryInt .at47).w 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_03 : ∀ a : Fin 16,
    packedPoint.w 3 (entryNumber.symm a) =
      (binaryInt .at47).w 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_04 : ∀ a : Fin 16,
    packedPoint.w 4 (entryNumber.symm a) =
      (binaryInt .at47).w 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_05 : ∀ a : Fin 16,
    packedPoint.w 5 (entryNumber.symm a) =
      (binaryInt .at47).w 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_06 : ∀ a : Fin 16,
    packedPoint.w 6 (entryNumber.symm a) =
      (binaryInt .at47).w 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_07 : ∀ a : Fin 16,
    packedPoint.w 7 (entryNumber.symm a) =
      (binaryInt .at47).w 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_08 : ∀ a : Fin 16,
    packedPoint.w 8 (entryNumber.symm a) =
      (binaryInt .at47).w 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_09 : ∀ a : Fin 16,
    packedPoint.w 9 (entryNumber.symm a) =
      (binaryInt .at47).w 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_10 : ∀ a : Fin 16,
    packedPoint.w 10 (entryNumber.symm a) =
      (binaryInt .at47).w 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_11 : ∀ a : Fin 16,
    packedPoint.w 11 (entryNumber.symm a) =
      (binaryInt .at47).w 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_12 : ∀ a : Fin 16,
    packedPoint.w 12 (entryNumber.symm a) =
      (binaryInt .at47).w 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_13 : ∀ a : Fin 16,
    packedPoint.w 13 (entryNumber.symm a) =
      (binaryInt .at47).w 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_14 : ∀ a : Fin 16,
    packedPoint.w 14 (entryNumber.symm a) =
      (binaryInt .at47).w 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_15 : ∀ a : Fin 16,
    packedPoint.w 15 (entryNumber.symm a) =
      (binaryInt .at47).w 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_16 : ∀ a : Fin 16,
    packedPoint.w 16 (entryNumber.symm a) =
      (binaryInt .at47).w 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_17 : ∀ a : Fin 16,
    packedPoint.w 17 (entryNumber.symm a) =
      (binaryInt .at47).w 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_18 : ∀ a : Fin 16,
    packedPoint.w 18 (entryNumber.symm a) =
      (binaryInt .at47).w 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_19 : ∀ a : Fin 16,
    packedPoint.w 19 (entryNumber.symm a) =
      (binaryInt .at47).w 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_20 : ∀ a : Fin 16,
    packedPoint.w 20 (entryNumber.symm a) =
      (binaryInt .at47).w 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_21 : ∀ a : Fin 16,
    packedPoint.w 21 (entryNumber.symm a) =
      (binaryInt .at47).w 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_22 : ∀ a : Fin 16,
    packedPoint.w 22 (entryNumber.symm a) =
      (binaryInt .at47).w 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_23 : ∀ a : Fin 16,
    packedPoint.w 23 (entryNumber.symm a) =
      (binaryInt .at47).w 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_24 : ∀ a : Fin 16,
    packedPoint.w 24 (entryNumber.symm a) =
      (binaryInt .at47).w 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_25 : ∀ a : Fin 16,
    packedPoint.w 25 (entryNumber.symm a) =
      (binaryInt .at47).w 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_26 : ∀ a : Fin 16,
    packedPoint.w 26 (entryNumber.symm a) =
      (binaryInt .at47).w 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_27 : ∀ a : Fin 16,
    packedPoint.w 27 (entryNumber.symm a) =
      (binaryInt .at47).w 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_28 : ∀ a : Fin 16,
    packedPoint.w 28 (entryNumber.symm a) =
      (binaryInt .at47).w 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_29 : ∀ a : Fin 16,
    packedPoint.w 29 (entryNumber.symm a) =
      (binaryInt .at47).w 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_30 : ∀ a : Fin 16,
    packedPoint.w 30 (entryNumber.symm a) =
      (binaryInt .at47).w 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_31 : ∀ a : Fin 16,
    packedPoint.w 31 (entryNumber.symm a) =
      (binaryInt .at47).w 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_32 : ∀ a : Fin 16,
    packedPoint.w 32 (entryNumber.symm a) =
      (binaryInt .at47).w 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_33 : ∀ a : Fin 16,
    packedPoint.w 33 (entryNumber.symm a) =
      (binaryInt .at47).w 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_34 : ∀ a : Fin 16,
    packedPoint.w 34 (entryNumber.symm a) =
      (binaryInt .at47).w 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_35 : ∀ a : Fin 16,
    packedPoint.w 35 (entryNumber.symm a) =
      (binaryInt .at47).w 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_36 : ∀ a : Fin 16,
    packedPoint.w 36 (entryNumber.symm a) =
      (binaryInt .at47).w 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_37 : ∀ a : Fin 16,
    packedPoint.w 37 (entryNumber.symm a) =
      (binaryInt .at47).w 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_38 : ∀ a : Fin 16,
    packedPoint.w 38 (entryNumber.symm a) =
      (binaryInt .at47).w 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_39 : ∀ a : Fin 16,
    packedPoint.w 39 (entryNumber.symm a) =
      (binaryInt .at47).w 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_40 : ∀ a : Fin 16,
    packedPoint.w 40 (entryNumber.symm a) =
      (binaryInt .at47).w 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_41 : ∀ a : Fin 16,
    packedPoint.w 41 (entryNumber.symm a) =
      (binaryInt .at47).w 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_42 : ∀ a : Fin 16,
    packedPoint.w 42 (entryNumber.symm a) =
      (binaryInt .at47).w 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_43 : ∀ a : Fin 16,
    packedPoint.w 43 (entryNumber.symm a) =
      (binaryInt .at47).w 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_44 : ∀ a : Fin 16,
    packedPoint.w 44 (entryNumber.symm a) =
      (binaryInt .at47).w 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_45 : ∀ a : Fin 16,
    packedPoint.w 45 (entryNumber.symm a) =
      (binaryInt .at47).w 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_46 : ∀ a : Fin 16,
    packedPoint.w 46 (entryNumber.symm a) =
      (binaryInt .at47).w 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_eq : packedPoint.w = (binaryInt .at47).w := by
  funext s a
  obtain ⟨j, rfl⟩ := entryNumber.symm.surjective a
  fin_cases s
  · exact factor_w_00 j
  · exact factor_w_01 j
  · exact factor_w_02 j
  · exact factor_w_03 j
  · exact factor_w_04 j
  · exact factor_w_05 j
  · exact factor_w_06 j
  · exact factor_w_07 j
  · exact factor_w_08 j
  · exact factor_w_09 j
  · exact factor_w_10 j
  · exact factor_w_11 j
  · exact factor_w_12 j
  · exact factor_w_13 j
  · exact factor_w_14 j
  · exact factor_w_15 j
  · exact factor_w_16 j
  · exact factor_w_17 j
  · exact factor_w_18 j
  · exact factor_w_19 j
  · exact factor_w_20 j
  · exact factor_w_21 j
  · exact factor_w_22 j
  · exact factor_w_23 j
  · exact factor_w_24 j
  · exact factor_w_25 j
  · exact factor_w_26 j
  · exact factor_w_27 j
  · exact factor_w_28 j
  · exact factor_w_29 j
  · exact factor_w_30 j
  · exact factor_w_31 j
  · exact factor_w_32 j
  · exact factor_w_33 j
  · exact factor_w_34 j
  · exact factor_w_35 j
  · exact factor_w_36 j
  · exact factor_w_37 j
  · exact factor_w_38 j
  · exact factor_w_39 j
  · exact factor_w_40 j
  · exact factor_w_41 j
  · exact factor_w_42 j
  · exact factor_w_43 j
  · exact factor_w_44 j
  · exact factor_w_45 j
  · exact factor_w_46 j

theorem packedPoint_eq : packedPoint = binaryInt .at47 :=
  point_eq_of_fields _ _ factor_u_eq factor_v_eq factor_w_eq

end Brent.Paper2.BinaryLift.DualCertificates.AT47
