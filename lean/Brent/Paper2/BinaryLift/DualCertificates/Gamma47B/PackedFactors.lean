import Brent.Paper2.BinaryLift.PackedDualCertificate

/-! Compact factor words, bound to the original integer point by kernel decisions. -/
namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def factorWords : Array Nat := #[
  0x000b, 0x1011, 0x590c, 0x000d, 0x1101, 0x0356, 0x000e, 0x1110, 0x309a, 0x005e, 0x1415, 0xc095, 0x006d, 0x1891, 0x0c59, 0x0070,
  0xc148, 0x0011, 0x009e, 0x9118, 0x0099, 0x00ad, 0x5141, 0x0055, 0x00b0, 0x1c95, 0x84d1, 0x00dd, 0x58d1, 0x0451, 0x00ee, 0x941d,
  0x8091, 0x030d, 0x1198, 0x03a9, 0x036d, 0x8808, 0x0ca9, 0x039d, 0x9990, 0x00a9, 0x050b, 0x1312, 0xa903, 0x0700, 0xa821, 0x0101,
  0x0a0d, 0x3121, 0x0303, 0x0b0b, 0x9b12, 0x8901, 0x0c0b, 0x9811, 0x0909, 0x0c6d, 0x9099, 0x0c09, 0x0c92, 0x0888, 0x0009, 0x0d0d,
  0x31b8, 0x0321, 0x0e00, 0x139a, 0x8b21, 0x300e, 0x1145, 0x3065, 0x305e, 0x4440, 0xc065, 0x30ae, 0x5505, 0x0065, 0x600b, 0x1321,
  0x5603, 0x650b, 0x2022, 0xa603, 0x6a0b, 0x3303, 0x0603, 0x7000, 0x6412, 0x1001, 0x7777, 0x0fff, 0x0001, 0x7be5, 0x6bed, 0x8001,
  0x900e, 0x3112, 0x3003, 0x950b, 0x3330, 0xa003, 0x9a04, 0x0222, 0x0003, 0xb00b, 0x5721, 0x5401, 0xb7d6, 0xa7de, 0x0401, 0xbbbb,
  0xf0ff, 0x8401, 0xc00b, 0x5411, 0x5005, 0xc05e, 0x5055, 0xc005, 0xc0a1, 0x0444, 0x0005, 0xd000, 0x1365, 0x7421, 0xdddd, 0xff0f,
  0x0421, 0xdeb0, 0xec6a, 0x8421, 0xe00e, 0x3147, 0x3021, 0xed73, 0xceb7, 0x0021, 0xeeee, 0xfff0, 0x8021
]

private def factorMask (s : Term47) (m : Mode) : Nat :=
  factorWords.getD (3*s.val + (match m with | .u => 0 | .v => 1 | .w => 2)) 0

def packedPoint : Decomposition Int Vertex Term47 := maskedPoint factorMask

private theorem factor_u_00 : ∀ a : Fin 16,
    packedPoint.u 0 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_01 : ∀ a : Fin 16,
    packedPoint.u 1 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_02 : ∀ a : Fin 16,
    packedPoint.u 2 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_03 : ∀ a : Fin 16,
    packedPoint.u 3 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_04 : ∀ a : Fin 16,
    packedPoint.u 4 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_05 : ∀ a : Fin 16,
    packedPoint.u 5 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_06 : ∀ a : Fin 16,
    packedPoint.u 6 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_07 : ∀ a : Fin 16,
    packedPoint.u 7 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_08 : ∀ a : Fin 16,
    packedPoint.u 8 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_09 : ∀ a : Fin 16,
    packedPoint.u 9 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_10 : ∀ a : Fin 16,
    packedPoint.u 10 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_11 : ∀ a : Fin 16,
    packedPoint.u 11 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_12 : ∀ a : Fin 16,
    packedPoint.u 12 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_13 : ∀ a : Fin 16,
    packedPoint.u 13 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_14 : ∀ a : Fin 16,
    packedPoint.u 14 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_15 : ∀ a : Fin 16,
    packedPoint.u 15 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_16 : ∀ a : Fin 16,
    packedPoint.u 16 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_17 : ∀ a : Fin 16,
    packedPoint.u 17 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_18 : ∀ a : Fin 16,
    packedPoint.u 18 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_19 : ∀ a : Fin 16,
    packedPoint.u 19 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_20 : ∀ a : Fin 16,
    packedPoint.u 20 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_21 : ∀ a : Fin 16,
    packedPoint.u 21 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_22 : ∀ a : Fin 16,
    packedPoint.u 22 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_23 : ∀ a : Fin 16,
    packedPoint.u 23 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_24 : ∀ a : Fin 16,
    packedPoint.u 24 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_25 : ∀ a : Fin 16,
    packedPoint.u 25 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_26 : ∀ a : Fin 16,
    packedPoint.u 26 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_27 : ∀ a : Fin 16,
    packedPoint.u 27 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_28 : ∀ a : Fin 16,
    packedPoint.u 28 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_29 : ∀ a : Fin 16,
    packedPoint.u 29 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_30 : ∀ a : Fin 16,
    packedPoint.u 30 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_31 : ∀ a : Fin 16,
    packedPoint.u 31 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_32 : ∀ a : Fin 16,
    packedPoint.u 32 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_33 : ∀ a : Fin 16,
    packedPoint.u 33 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_34 : ∀ a : Fin 16,
    packedPoint.u 34 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_35 : ∀ a : Fin 16,
    packedPoint.u 35 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_36 : ∀ a : Fin 16,
    packedPoint.u 36 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_37 : ∀ a : Fin 16,
    packedPoint.u 37 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_38 : ∀ a : Fin 16,
    packedPoint.u 38 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_39 : ∀ a : Fin 16,
    packedPoint.u 39 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_40 : ∀ a : Fin 16,
    packedPoint.u 40 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_41 : ∀ a : Fin 16,
    packedPoint.u 41 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_42 : ∀ a : Fin 16,
    packedPoint.u 42 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_43 : ∀ a : Fin 16,
    packedPoint.u 43 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_44 : ∀ a : Fin 16,
    packedPoint.u 44 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_45 : ∀ a : Fin 16,
    packedPoint.u 45 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_46 : ∀ a : Fin 16,
    packedPoint.u 46 (entryNumber.symm a) =
      (binaryInt .gamma47B).u 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_u_eq : packedPoint.u = (binaryInt .gamma47B).u := by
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
      (binaryInt .gamma47B).v 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_01 : ∀ a : Fin 16,
    packedPoint.v 1 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_02 : ∀ a : Fin 16,
    packedPoint.v 2 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_03 : ∀ a : Fin 16,
    packedPoint.v 3 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_04 : ∀ a : Fin 16,
    packedPoint.v 4 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_05 : ∀ a : Fin 16,
    packedPoint.v 5 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_06 : ∀ a : Fin 16,
    packedPoint.v 6 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_07 : ∀ a : Fin 16,
    packedPoint.v 7 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_08 : ∀ a : Fin 16,
    packedPoint.v 8 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_09 : ∀ a : Fin 16,
    packedPoint.v 9 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_10 : ∀ a : Fin 16,
    packedPoint.v 10 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_11 : ∀ a : Fin 16,
    packedPoint.v 11 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_12 : ∀ a : Fin 16,
    packedPoint.v 12 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_13 : ∀ a : Fin 16,
    packedPoint.v 13 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_14 : ∀ a : Fin 16,
    packedPoint.v 14 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_15 : ∀ a : Fin 16,
    packedPoint.v 15 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_16 : ∀ a : Fin 16,
    packedPoint.v 16 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_17 : ∀ a : Fin 16,
    packedPoint.v 17 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_18 : ∀ a : Fin 16,
    packedPoint.v 18 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_19 : ∀ a : Fin 16,
    packedPoint.v 19 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_20 : ∀ a : Fin 16,
    packedPoint.v 20 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_21 : ∀ a : Fin 16,
    packedPoint.v 21 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_22 : ∀ a : Fin 16,
    packedPoint.v 22 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_23 : ∀ a : Fin 16,
    packedPoint.v 23 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_24 : ∀ a : Fin 16,
    packedPoint.v 24 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_25 : ∀ a : Fin 16,
    packedPoint.v 25 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_26 : ∀ a : Fin 16,
    packedPoint.v 26 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_27 : ∀ a : Fin 16,
    packedPoint.v 27 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_28 : ∀ a : Fin 16,
    packedPoint.v 28 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_29 : ∀ a : Fin 16,
    packedPoint.v 29 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_30 : ∀ a : Fin 16,
    packedPoint.v 30 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_31 : ∀ a : Fin 16,
    packedPoint.v 31 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_32 : ∀ a : Fin 16,
    packedPoint.v 32 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_33 : ∀ a : Fin 16,
    packedPoint.v 33 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_34 : ∀ a : Fin 16,
    packedPoint.v 34 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_35 : ∀ a : Fin 16,
    packedPoint.v 35 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_36 : ∀ a : Fin 16,
    packedPoint.v 36 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_37 : ∀ a : Fin 16,
    packedPoint.v 37 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_38 : ∀ a : Fin 16,
    packedPoint.v 38 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_39 : ∀ a : Fin 16,
    packedPoint.v 39 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_40 : ∀ a : Fin 16,
    packedPoint.v 40 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_41 : ∀ a : Fin 16,
    packedPoint.v 41 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_42 : ∀ a : Fin 16,
    packedPoint.v 42 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_43 : ∀ a : Fin 16,
    packedPoint.v 43 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_44 : ∀ a : Fin 16,
    packedPoint.v 44 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_45 : ∀ a : Fin 16,
    packedPoint.v 45 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_46 : ∀ a : Fin 16,
    packedPoint.v 46 (entryNumber.symm a) =
      (binaryInt .gamma47B).v 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_v_eq : packedPoint.v = (binaryInt .gamma47B).v := by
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
      (binaryInt .gamma47B).w 0 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_01 : ∀ a : Fin 16,
    packedPoint.w 1 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 1 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_02 : ∀ a : Fin 16,
    packedPoint.w 2 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 2 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_03 : ∀ a : Fin 16,
    packedPoint.w 3 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 3 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_04 : ∀ a : Fin 16,
    packedPoint.w 4 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 4 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_05 : ∀ a : Fin 16,
    packedPoint.w 5 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 5 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_06 : ∀ a : Fin 16,
    packedPoint.w 6 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 6 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_07 : ∀ a : Fin 16,
    packedPoint.w 7 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 7 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_08 : ∀ a : Fin 16,
    packedPoint.w 8 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 8 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_09 : ∀ a : Fin 16,
    packedPoint.w 9 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 9 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_10 : ∀ a : Fin 16,
    packedPoint.w 10 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 10 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_11 : ∀ a : Fin 16,
    packedPoint.w 11 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 11 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_12 : ∀ a : Fin 16,
    packedPoint.w 12 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 12 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_13 : ∀ a : Fin 16,
    packedPoint.w 13 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 13 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_14 : ∀ a : Fin 16,
    packedPoint.w 14 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 14 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_15 : ∀ a : Fin 16,
    packedPoint.w 15 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 15 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_16 : ∀ a : Fin 16,
    packedPoint.w 16 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 16 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_17 : ∀ a : Fin 16,
    packedPoint.w 17 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 17 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_18 : ∀ a : Fin 16,
    packedPoint.w 18 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 18 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_19 : ∀ a : Fin 16,
    packedPoint.w 19 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 19 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_20 : ∀ a : Fin 16,
    packedPoint.w 20 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 20 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_21 : ∀ a : Fin 16,
    packedPoint.w 21 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 21 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_22 : ∀ a : Fin 16,
    packedPoint.w 22 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 22 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_23 : ∀ a : Fin 16,
    packedPoint.w 23 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 23 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_24 : ∀ a : Fin 16,
    packedPoint.w 24 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 24 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_25 : ∀ a : Fin 16,
    packedPoint.w 25 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 25 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_26 : ∀ a : Fin 16,
    packedPoint.w 26 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 26 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_27 : ∀ a : Fin 16,
    packedPoint.w 27 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 27 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_28 : ∀ a : Fin 16,
    packedPoint.w 28 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 28 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_29 : ∀ a : Fin 16,
    packedPoint.w 29 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 29 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_30 : ∀ a : Fin 16,
    packedPoint.w 30 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 30 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_31 : ∀ a : Fin 16,
    packedPoint.w 31 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 31 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_32 : ∀ a : Fin 16,
    packedPoint.w 32 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 32 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_33 : ∀ a : Fin 16,
    packedPoint.w 33 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 33 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_34 : ∀ a : Fin 16,
    packedPoint.w 34 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 34 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_35 : ∀ a : Fin 16,
    packedPoint.w 35 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 35 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_36 : ∀ a : Fin 16,
    packedPoint.w 36 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 36 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_37 : ∀ a : Fin 16,
    packedPoint.w 37 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 37 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_38 : ∀ a : Fin 16,
    packedPoint.w 38 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 38 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_39 : ∀ a : Fin 16,
    packedPoint.w 39 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 39 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_40 : ∀ a : Fin 16,
    packedPoint.w 40 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 40 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_41 : ∀ a : Fin 16,
    packedPoint.w 41 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 41 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_42 : ∀ a : Fin 16,
    packedPoint.w 42 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 42 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_43 : ∀ a : Fin 16,
    packedPoint.w 43 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 43 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_44 : ∀ a : Fin 16,
    packedPoint.w 44 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 44 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_45 : ∀ a : Fin 16,
    packedPoint.w 45 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 45 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_46 : ∀ a : Fin 16,
    packedPoint.w 46 (entryNumber.symm a) =
      (binaryInt .gamma47B).w 46 (entryNumber.symm a) := by
  decide +kernel

private theorem factor_w_eq : packedPoint.w = (binaryInt .gamma47B).w := by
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

theorem packedPoint_eq : packedPoint = binaryInt .gamma47B :=
  point_eq_of_fields _ _ factor_u_eq factor_v_eq factor_w_eq

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
