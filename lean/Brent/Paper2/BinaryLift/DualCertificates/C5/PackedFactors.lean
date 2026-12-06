import Brent.Paper2.BinaryLift.PackedDualCertificate

/-! Compact factor words, bound to the original integer point by kernel decisions. -/
namespace Brent.Paper2.BinaryLift.DualCertificates.C5
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def factorWords : Array Nat := #[
  0x0001, 0x0001, 0x0001, 0x2000, 0x2212, 0x1222, 0x9800, 0xb282, 0x8088, 0x0800, 0x1888, 0x8188, 0x0230, 0x4272, 0x4044, 0xc06e,
  0x0200, 0x4282, 0x953e, 0x4280, 0x4280, 0x950d, 0x0008, 0x0008, 0x4500, 0x4d84, 0x0888, 0x903b, 0x0002, 0x0002, 0x4600, 0x4484,
  0x4888, 0xa800, 0x2282, 0x8288, 0x9080, 0xb288, 0x2202, 0x0100, 0x4d8d, 0x0100, 0x0537, 0x0004, 0x0004, 0x9b30, 0x4282, 0x0200,
  0x2030, 0x4274, 0x0222, 0x0004, 0x0100, 0x4d8d, 0x0240, 0x4444, 0x4444, 0xa008, 0x2202, 0xb288, 0xc008, 0x8088, 0xb282, 0x7530,
  0x4284, 0x4000, 0x4000, 0x8188, 0x1888, 0xc080, 0x8288, 0x2282, 0x2060, 0x4244, 0x4222, 0x0040, 0x4144, 0x4414, 0xa60e, 0x0080,
  0x4288, 0x0540, 0x4d88, 0x4404, 0x0c04, 0x0888, 0x4d84, 0x0cae, 0x4000, 0x4284, 0x4800, 0x8888, 0x8888, 0x0002, 0x0010, 0x4277,
  0x0032, 0x4276, 0x4276, 0x0062, 0x4044, 0x4272, 0x0008, 0x1000, 0xb28b, 0x0c40, 0x4888, 0x4484, 0x0604, 0x4404, 0x4d88, 0x0200,
  0x4414, 0x4144, 0x1000, 0xb28b, 0x1000, 0x2080, 0x2222, 0x2222, 0x00a2, 0x0222, 0x4274, 0x02a0, 0x4222, 0x4244, 0x95d0, 0x4288,
  0x0080, 0x0080, 0x1222, 0x2212, 0x0010, 0x4277, 0x0010, 0x9008, 0xb28a, 0xb28a, 0x0504, 0x4d8c, 0x4d8c
]

private def factorMask (s : Term47) (m : Mode) : Nat :=
  factorWords.getD (3*s.val + (match m with | .u => 0 | .v => 1 | .w => 2)) 0

def packedPoint : Decomposition Int Vertex Term47 := maskedPoint factorMask

private theorem factor_u_00 : ∀ a : Fin 16,
    packedPoint.u 0 (entryNumber.symm a) =
      (binaryInt .c5).u 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_01 : ∀ a : Fin 16,
    packedPoint.u 1 (entryNumber.symm a) =
      (binaryInt .c5).u 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_02 : ∀ a : Fin 16,
    packedPoint.u 2 (entryNumber.symm a) =
      (binaryInt .c5).u 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_03 : ∀ a : Fin 16,
    packedPoint.u 3 (entryNumber.symm a) =
      (binaryInt .c5).u 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_04 : ∀ a : Fin 16,
    packedPoint.u 4 (entryNumber.symm a) =
      (binaryInt .c5).u 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_05 : ∀ a : Fin 16,
    packedPoint.u 5 (entryNumber.symm a) =
      (binaryInt .c5).u 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_06 : ∀ a : Fin 16,
    packedPoint.u 6 (entryNumber.symm a) =
      (binaryInt .c5).u 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_07 : ∀ a : Fin 16,
    packedPoint.u 7 (entryNumber.symm a) =
      (binaryInt .c5).u 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_08 : ∀ a : Fin 16,
    packedPoint.u 8 (entryNumber.symm a) =
      (binaryInt .c5).u 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_09 : ∀ a : Fin 16,
    packedPoint.u 9 (entryNumber.symm a) =
      (binaryInt .c5).u 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_10 : ∀ a : Fin 16,
    packedPoint.u 10 (entryNumber.symm a) =
      (binaryInt .c5).u 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_11 : ∀ a : Fin 16,
    packedPoint.u 11 (entryNumber.symm a) =
      (binaryInt .c5).u 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_12 : ∀ a : Fin 16,
    packedPoint.u 12 (entryNumber.symm a) =
      (binaryInt .c5).u 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_13 : ∀ a : Fin 16,
    packedPoint.u 13 (entryNumber.symm a) =
      (binaryInt .c5).u 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_14 : ∀ a : Fin 16,
    packedPoint.u 14 (entryNumber.symm a) =
      (binaryInt .c5).u 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_15 : ∀ a : Fin 16,
    packedPoint.u 15 (entryNumber.symm a) =
      (binaryInt .c5).u 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_16 : ∀ a : Fin 16,
    packedPoint.u 16 (entryNumber.symm a) =
      (binaryInt .c5).u 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_17 : ∀ a : Fin 16,
    packedPoint.u 17 (entryNumber.symm a) =
      (binaryInt .c5).u 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_18 : ∀ a : Fin 16,
    packedPoint.u 18 (entryNumber.symm a) =
      (binaryInt .c5).u 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_19 : ∀ a : Fin 16,
    packedPoint.u 19 (entryNumber.symm a) =
      (binaryInt .c5).u 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_20 : ∀ a : Fin 16,
    packedPoint.u 20 (entryNumber.symm a) =
      (binaryInt .c5).u 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_21 : ∀ a : Fin 16,
    packedPoint.u 21 (entryNumber.symm a) =
      (binaryInt .c5).u 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_22 : ∀ a : Fin 16,
    packedPoint.u 22 (entryNumber.symm a) =
      (binaryInt .c5).u 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_23 : ∀ a : Fin 16,
    packedPoint.u 23 (entryNumber.symm a) =
      (binaryInt .c5).u 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_24 : ∀ a : Fin 16,
    packedPoint.u 24 (entryNumber.symm a) =
      (binaryInt .c5).u 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_25 : ∀ a : Fin 16,
    packedPoint.u 25 (entryNumber.symm a) =
      (binaryInt .c5).u 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_26 : ∀ a : Fin 16,
    packedPoint.u 26 (entryNumber.symm a) =
      (binaryInt .c5).u 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_27 : ∀ a : Fin 16,
    packedPoint.u 27 (entryNumber.symm a) =
      (binaryInt .c5).u 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_28 : ∀ a : Fin 16,
    packedPoint.u 28 (entryNumber.symm a) =
      (binaryInt .c5).u 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_29 : ∀ a : Fin 16,
    packedPoint.u 29 (entryNumber.symm a) =
      (binaryInt .c5).u 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_30 : ∀ a : Fin 16,
    packedPoint.u 30 (entryNumber.symm a) =
      (binaryInt .c5).u 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_31 : ∀ a : Fin 16,
    packedPoint.u 31 (entryNumber.symm a) =
      (binaryInt .c5).u 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_32 : ∀ a : Fin 16,
    packedPoint.u 32 (entryNumber.symm a) =
      (binaryInt .c5).u 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_33 : ∀ a : Fin 16,
    packedPoint.u 33 (entryNumber.symm a) =
      (binaryInt .c5).u 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_34 : ∀ a : Fin 16,
    packedPoint.u 34 (entryNumber.symm a) =
      (binaryInt .c5).u 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_35 : ∀ a : Fin 16,
    packedPoint.u 35 (entryNumber.symm a) =
      (binaryInt .c5).u 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_36 : ∀ a : Fin 16,
    packedPoint.u 36 (entryNumber.symm a) =
      (binaryInt .c5).u 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_37 : ∀ a : Fin 16,
    packedPoint.u 37 (entryNumber.symm a) =
      (binaryInt .c5).u 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_38 : ∀ a : Fin 16,
    packedPoint.u 38 (entryNumber.symm a) =
      (binaryInt .c5).u 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_39 : ∀ a : Fin 16,
    packedPoint.u 39 (entryNumber.symm a) =
      (binaryInt .c5).u 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_40 : ∀ a : Fin 16,
    packedPoint.u 40 (entryNumber.symm a) =
      (binaryInt .c5).u 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_41 : ∀ a : Fin 16,
    packedPoint.u 41 (entryNumber.symm a) =
      (binaryInt .c5).u 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_42 : ∀ a : Fin 16,
    packedPoint.u 42 (entryNumber.symm a) =
      (binaryInt .c5).u 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_43 : ∀ a : Fin 16,
    packedPoint.u 43 (entryNumber.symm a) =
      (binaryInt .c5).u 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_44 : ∀ a : Fin 16,
    packedPoint.u 44 (entryNumber.symm a) =
      (binaryInt .c5).u 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_45 : ∀ a : Fin 16,
    packedPoint.u 45 (entryNumber.symm a) =
      (binaryInt .c5).u 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_46 : ∀ a : Fin 16,
    packedPoint.u 46 (entryNumber.symm a) =
      (binaryInt .c5).u 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_eq : packedPoint.u = (binaryInt .c5).u := by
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
      (binaryInt .c5).v 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_01 : ∀ a : Fin 16,
    packedPoint.v 1 (entryNumber.symm a) =
      (binaryInt .c5).v 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_02 : ∀ a : Fin 16,
    packedPoint.v 2 (entryNumber.symm a) =
      (binaryInt .c5).v 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_03 : ∀ a : Fin 16,
    packedPoint.v 3 (entryNumber.symm a) =
      (binaryInt .c5).v 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_04 : ∀ a : Fin 16,
    packedPoint.v 4 (entryNumber.symm a) =
      (binaryInt .c5).v 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_05 : ∀ a : Fin 16,
    packedPoint.v 5 (entryNumber.symm a) =
      (binaryInt .c5).v 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_06 : ∀ a : Fin 16,
    packedPoint.v 6 (entryNumber.symm a) =
      (binaryInt .c5).v 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_07 : ∀ a : Fin 16,
    packedPoint.v 7 (entryNumber.symm a) =
      (binaryInt .c5).v 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_08 : ∀ a : Fin 16,
    packedPoint.v 8 (entryNumber.symm a) =
      (binaryInt .c5).v 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_09 : ∀ a : Fin 16,
    packedPoint.v 9 (entryNumber.symm a) =
      (binaryInt .c5).v 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_10 : ∀ a : Fin 16,
    packedPoint.v 10 (entryNumber.symm a) =
      (binaryInt .c5).v 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_11 : ∀ a : Fin 16,
    packedPoint.v 11 (entryNumber.symm a) =
      (binaryInt .c5).v 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_12 : ∀ a : Fin 16,
    packedPoint.v 12 (entryNumber.symm a) =
      (binaryInt .c5).v 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_13 : ∀ a : Fin 16,
    packedPoint.v 13 (entryNumber.symm a) =
      (binaryInt .c5).v 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_14 : ∀ a : Fin 16,
    packedPoint.v 14 (entryNumber.symm a) =
      (binaryInt .c5).v 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_15 : ∀ a : Fin 16,
    packedPoint.v 15 (entryNumber.symm a) =
      (binaryInt .c5).v 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_16 : ∀ a : Fin 16,
    packedPoint.v 16 (entryNumber.symm a) =
      (binaryInt .c5).v 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_17 : ∀ a : Fin 16,
    packedPoint.v 17 (entryNumber.symm a) =
      (binaryInt .c5).v 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_18 : ∀ a : Fin 16,
    packedPoint.v 18 (entryNumber.symm a) =
      (binaryInt .c5).v 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_19 : ∀ a : Fin 16,
    packedPoint.v 19 (entryNumber.symm a) =
      (binaryInt .c5).v 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_20 : ∀ a : Fin 16,
    packedPoint.v 20 (entryNumber.symm a) =
      (binaryInt .c5).v 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_21 : ∀ a : Fin 16,
    packedPoint.v 21 (entryNumber.symm a) =
      (binaryInt .c5).v 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_22 : ∀ a : Fin 16,
    packedPoint.v 22 (entryNumber.symm a) =
      (binaryInt .c5).v 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_23 : ∀ a : Fin 16,
    packedPoint.v 23 (entryNumber.symm a) =
      (binaryInt .c5).v 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_24 : ∀ a : Fin 16,
    packedPoint.v 24 (entryNumber.symm a) =
      (binaryInt .c5).v 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_25 : ∀ a : Fin 16,
    packedPoint.v 25 (entryNumber.symm a) =
      (binaryInt .c5).v 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_26 : ∀ a : Fin 16,
    packedPoint.v 26 (entryNumber.symm a) =
      (binaryInt .c5).v 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_27 : ∀ a : Fin 16,
    packedPoint.v 27 (entryNumber.symm a) =
      (binaryInt .c5).v 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_28 : ∀ a : Fin 16,
    packedPoint.v 28 (entryNumber.symm a) =
      (binaryInt .c5).v 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_29 : ∀ a : Fin 16,
    packedPoint.v 29 (entryNumber.symm a) =
      (binaryInt .c5).v 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_30 : ∀ a : Fin 16,
    packedPoint.v 30 (entryNumber.symm a) =
      (binaryInt .c5).v 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_31 : ∀ a : Fin 16,
    packedPoint.v 31 (entryNumber.symm a) =
      (binaryInt .c5).v 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_32 : ∀ a : Fin 16,
    packedPoint.v 32 (entryNumber.symm a) =
      (binaryInt .c5).v 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_33 : ∀ a : Fin 16,
    packedPoint.v 33 (entryNumber.symm a) =
      (binaryInt .c5).v 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_34 : ∀ a : Fin 16,
    packedPoint.v 34 (entryNumber.symm a) =
      (binaryInt .c5).v 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_35 : ∀ a : Fin 16,
    packedPoint.v 35 (entryNumber.symm a) =
      (binaryInt .c5).v 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_36 : ∀ a : Fin 16,
    packedPoint.v 36 (entryNumber.symm a) =
      (binaryInt .c5).v 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_37 : ∀ a : Fin 16,
    packedPoint.v 37 (entryNumber.symm a) =
      (binaryInt .c5).v 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_38 : ∀ a : Fin 16,
    packedPoint.v 38 (entryNumber.symm a) =
      (binaryInt .c5).v 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_39 : ∀ a : Fin 16,
    packedPoint.v 39 (entryNumber.symm a) =
      (binaryInt .c5).v 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_40 : ∀ a : Fin 16,
    packedPoint.v 40 (entryNumber.symm a) =
      (binaryInt .c5).v 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_41 : ∀ a : Fin 16,
    packedPoint.v 41 (entryNumber.symm a) =
      (binaryInt .c5).v 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_42 : ∀ a : Fin 16,
    packedPoint.v 42 (entryNumber.symm a) =
      (binaryInt .c5).v 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_43 : ∀ a : Fin 16,
    packedPoint.v 43 (entryNumber.symm a) =
      (binaryInt .c5).v 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_44 : ∀ a : Fin 16,
    packedPoint.v 44 (entryNumber.symm a) =
      (binaryInt .c5).v 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_45 : ∀ a : Fin 16,
    packedPoint.v 45 (entryNumber.symm a) =
      (binaryInt .c5).v 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_46 : ∀ a : Fin 16,
    packedPoint.v 46 (entryNumber.symm a) =
      (binaryInt .c5).v 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_eq : packedPoint.v = (binaryInt .c5).v := by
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
      (binaryInt .c5).w 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_01 : ∀ a : Fin 16,
    packedPoint.w 1 (entryNumber.symm a) =
      (binaryInt .c5).w 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_02 : ∀ a : Fin 16,
    packedPoint.w 2 (entryNumber.symm a) =
      (binaryInt .c5).w 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_03 : ∀ a : Fin 16,
    packedPoint.w 3 (entryNumber.symm a) =
      (binaryInt .c5).w 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_04 : ∀ a : Fin 16,
    packedPoint.w 4 (entryNumber.symm a) =
      (binaryInt .c5).w 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_05 : ∀ a : Fin 16,
    packedPoint.w 5 (entryNumber.symm a) =
      (binaryInt .c5).w 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_06 : ∀ a : Fin 16,
    packedPoint.w 6 (entryNumber.symm a) =
      (binaryInt .c5).w 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_07 : ∀ a : Fin 16,
    packedPoint.w 7 (entryNumber.symm a) =
      (binaryInt .c5).w 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_08 : ∀ a : Fin 16,
    packedPoint.w 8 (entryNumber.symm a) =
      (binaryInt .c5).w 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_09 : ∀ a : Fin 16,
    packedPoint.w 9 (entryNumber.symm a) =
      (binaryInt .c5).w 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_10 : ∀ a : Fin 16,
    packedPoint.w 10 (entryNumber.symm a) =
      (binaryInt .c5).w 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_11 : ∀ a : Fin 16,
    packedPoint.w 11 (entryNumber.symm a) =
      (binaryInt .c5).w 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_12 : ∀ a : Fin 16,
    packedPoint.w 12 (entryNumber.symm a) =
      (binaryInt .c5).w 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_13 : ∀ a : Fin 16,
    packedPoint.w 13 (entryNumber.symm a) =
      (binaryInt .c5).w 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_14 : ∀ a : Fin 16,
    packedPoint.w 14 (entryNumber.symm a) =
      (binaryInt .c5).w 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_15 : ∀ a : Fin 16,
    packedPoint.w 15 (entryNumber.symm a) =
      (binaryInt .c5).w 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_16 : ∀ a : Fin 16,
    packedPoint.w 16 (entryNumber.symm a) =
      (binaryInt .c5).w 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_17 : ∀ a : Fin 16,
    packedPoint.w 17 (entryNumber.symm a) =
      (binaryInt .c5).w 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_18 : ∀ a : Fin 16,
    packedPoint.w 18 (entryNumber.symm a) =
      (binaryInt .c5).w 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_19 : ∀ a : Fin 16,
    packedPoint.w 19 (entryNumber.symm a) =
      (binaryInt .c5).w 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_20 : ∀ a : Fin 16,
    packedPoint.w 20 (entryNumber.symm a) =
      (binaryInt .c5).w 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_21 : ∀ a : Fin 16,
    packedPoint.w 21 (entryNumber.symm a) =
      (binaryInt .c5).w 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_22 : ∀ a : Fin 16,
    packedPoint.w 22 (entryNumber.symm a) =
      (binaryInt .c5).w 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_23 : ∀ a : Fin 16,
    packedPoint.w 23 (entryNumber.symm a) =
      (binaryInt .c5).w 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_24 : ∀ a : Fin 16,
    packedPoint.w 24 (entryNumber.symm a) =
      (binaryInt .c5).w 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_25 : ∀ a : Fin 16,
    packedPoint.w 25 (entryNumber.symm a) =
      (binaryInt .c5).w 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_26 : ∀ a : Fin 16,
    packedPoint.w 26 (entryNumber.symm a) =
      (binaryInt .c5).w 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_27 : ∀ a : Fin 16,
    packedPoint.w 27 (entryNumber.symm a) =
      (binaryInt .c5).w 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_28 : ∀ a : Fin 16,
    packedPoint.w 28 (entryNumber.symm a) =
      (binaryInt .c5).w 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_29 : ∀ a : Fin 16,
    packedPoint.w 29 (entryNumber.symm a) =
      (binaryInt .c5).w 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_30 : ∀ a : Fin 16,
    packedPoint.w 30 (entryNumber.symm a) =
      (binaryInt .c5).w 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_31 : ∀ a : Fin 16,
    packedPoint.w 31 (entryNumber.symm a) =
      (binaryInt .c5).w 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_32 : ∀ a : Fin 16,
    packedPoint.w 32 (entryNumber.symm a) =
      (binaryInt .c5).w 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_33 : ∀ a : Fin 16,
    packedPoint.w 33 (entryNumber.symm a) =
      (binaryInt .c5).w 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_34 : ∀ a : Fin 16,
    packedPoint.w 34 (entryNumber.symm a) =
      (binaryInt .c5).w 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_35 : ∀ a : Fin 16,
    packedPoint.w 35 (entryNumber.symm a) =
      (binaryInt .c5).w 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_36 : ∀ a : Fin 16,
    packedPoint.w 36 (entryNumber.symm a) =
      (binaryInt .c5).w 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_37 : ∀ a : Fin 16,
    packedPoint.w 37 (entryNumber.symm a) =
      (binaryInt .c5).w 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_38 : ∀ a : Fin 16,
    packedPoint.w 38 (entryNumber.symm a) =
      (binaryInt .c5).w 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_39 : ∀ a : Fin 16,
    packedPoint.w 39 (entryNumber.symm a) =
      (binaryInt .c5).w 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_40 : ∀ a : Fin 16,
    packedPoint.w 40 (entryNumber.symm a) =
      (binaryInt .c5).w 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_41 : ∀ a : Fin 16,
    packedPoint.w 41 (entryNumber.symm a) =
      (binaryInt .c5).w 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_42 : ∀ a : Fin 16,
    packedPoint.w 42 (entryNumber.symm a) =
      (binaryInt .c5).w 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_43 : ∀ a : Fin 16,
    packedPoint.w 43 (entryNumber.symm a) =
      (binaryInt .c5).w 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_44 : ∀ a : Fin 16,
    packedPoint.w 44 (entryNumber.symm a) =
      (binaryInt .c5).w 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_45 : ∀ a : Fin 16,
    packedPoint.w 45 (entryNumber.symm a) =
      (binaryInt .c5).w 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_46 : ∀ a : Fin 16,
    packedPoint.w 46 (entryNumber.symm a) =
      (binaryInt .c5).w 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_eq : packedPoint.w = (binaryInt .c5).w := by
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

theorem packedPoint_eq : packedPoint = binaryInt .c5 :=
  point_eq_of_fields _ _ factor_u_eq factor_v_eq factor_w_eq

end Brent.Paper2.BinaryLift.DualCertificates.C5
