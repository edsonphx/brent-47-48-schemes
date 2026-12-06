import Brent.Paper2.BinaryLift.DualCertificates.KM47.Mask
import Brent.Paper2.BinaryLift.PackedDualCertificate

/-! Sixteen-bit slices of the existing dual mask. All lookup entries are checked against packedSlice of the original mask. -/
namespace Brent.Paper2.BinaryLift.DualCertificates.KM47
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def slices_u : Array Nat := #[
  0x0426, 0x0414, 0x0020, 0x0264, 0x0023, 0x0031, 0x0000, 0x0072, 0x0421, 0x0723, 0x0002, 0x0331, 0x0000, 0x0002, 0x0000, 0x0200,
  0x0622, 0x0426, 0x0020, 0x0200, 0x035a, 0x0023, 0x0000, 0x0022, 0x0703, 0x0421, 0x0002, 0x0221, 0x0220, 0x0020, 0x0000, 0x0020,
  0x0556, 0x0012, 0x0000, 0x0044, 0x0028, 0x0011, 0x0000, 0x0050, 0x0401, 0x0303, 0x0000, 0x0111, 0x0200, 0x0000, 0x0000, 0x0200,
  0x0222, 0x0000, 0x0020, 0x0000, 0x0122, 0x0002, 0x0000, 0x0000, 0x0020, 0x0000, 0x0000, 0x0000, 0x0000, 0x0002, 0x0000, 0x0020,
  0x0150, 0x0021, 0x0140, 0x0005, 0x0002, 0x0033, 0x0000, 0x0070, 0x0002, 0x0202, 0x0000, 0x0233, 0x0001, 0x0000, 0x0000, 0x0000,
  0x0150, 0x0110, 0x0040, 0x0150, 0x0229, 0x0002, 0x0000, 0x0000, 0x0202, 0x0002, 0x0000, 0x0002, 0x0001, 0x0101, 0x0100, 0x0000,
  0x0334, 0x0030, 0x0040, 0x0004, 0x0040, 0x0022, 0x0000, 0x0060, 0x0002, 0x0202, 0x0000, 0x0222, 0x0000, 0x0000, 0x0100, 0x0000,
  0x0002, 0x0000, 0x0100, 0x0000, 0x0229, 0x0001, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0001, 0x0000, 0x0000,
  0x0001, 0x0001, 0x0000, 0x0111, 0x0003, 0x0013, 0x0010, 0x0000, 0x0103, 0x0002, 0x0100, 0x0102, 0x0000, 0x0000, 0x0100, 0x0000,
  0x0101, 0x0011, 0x0110, 0x0011, 0x0101, 0x0003, 0x0000, 0x0000, 0x0101, 0x0102, 0x0000, 0x0102, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0010, 0x0000, 0x0010, 0x0000, 0x0002, 0x0002, 0x0000, 0x0000, 0x0001, 0x0002, 0x0001, 0x0002, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0117, 0x0000, 0x0010, 0x0000, 0x0171, 0x0000, 0x0000, 0x0000, 0x0003, 0x0000, 0x0001, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0020, 0x0000, 0x0020, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0020, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0020,
  0x0000, 0x0000, 0x0000, 0x0020, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0020,
  0x0000, 0x0020, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0020, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000
]

private def slices_v : Array Nat := #[
  0x0b00, 0x0310, 0x0000, 0x0310, 0x0ba1, 0x0397, 0x0000, 0x0000, 0x0f07, 0x0007, 0x0c00, 0x0017, 0x0030, 0x00a0, 0x0000, 0x0000,
  0x088f, 0x0006, 0x0000, 0x0000, 0x051b, 0x077a, 0x0000, 0x0003, 0x0972, 0x0775, 0x0003, 0x0770, 0x0000, 0x0009, 0x0000, 0x0000,
  0x0845, 0x0003, 0x0000, 0x0055, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x00a6, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0c74, 0x0265, 0x0e00, 0x0320, 0x0802, 0x0115, 0x0100, 0x0015, 0x0000, 0x0000, 0x0000, 0x0015, 0x0000, 0x0000, 0x0000, 0x0000,
  0x004b, 0x5052, 0x000b, 0x3001, 0x08ad, 0x0053, 0x0000, 0x0053, 0x0009, 0x5003, 0x0000, 0x0053, 0x0002, 0x0002, 0x0000, 0x300a,
  0x0034, 0x0000, 0x0070, 0x0025, 0x0842, 0x0000, 0x0000, 0x0055, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0a74, 0x0020, 0x0290, 0x0120, 0x0a0a, 0x0000, 0x0000, 0x0000, 0x0302, 0x0205, 0x0100, 0x0305, 0x0000, 0x0020, 0x0160, 0x0000,
  0x004a, 0x0000, 0x0000, 0x0003, 0x00a2, 0x0000, 0x0000, 0x0000, 0x0022, 0x0055, 0x0000, 0x0053, 0x0006, 0x0000, 0x0000, 0x0005,
  0x0007, 0x0003, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0007, 0x0003, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000
]

private def slices_w : Array Nat := #[
  0x0b30, 0x0b20, 0x0b20, 0x0000, 0x182a, 0x3010, 0x0000, 0x2030, 0x013b, 0x013b, 0x0500, 0x0511, 0x0000, 0x0000, 0x0000, 0x0000,
  0x2691, 0x05b3, 0x0203, 0x2031, 0x0b30, 0x0b20, 0x0b20, 0x0001, 0x0b30, 0x0a20, 0x0a30, 0x0101, 0x0000, 0x0000, 0x0000, 0x0000,
  0x000b, 0x0002, 0x0009, 0x0000, 0x0008, 0x0000, 0x0009, 0x0000, 0x0000, 0x0000, 0x0000, 0x0001, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0010, 0x0010, 0x0000, 0x0000, 0x0010, 0x0000, 0x0010, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x08a2, 0x0010, 0x08a3, 0x0000, 0x08a1, 0x000b, 0x0003, 0x0000, 0x0068, 0x000e, 0x0005, 0x0015, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0bbd, 0xbaa7, 0x0010, 0x8115, 0x08a2, 0x0010, 0x08a3, 0x0010, 0x0000, 0x0000, 0x0000, 0x0010, 0x820a, 0x8008, 0x0202, 0x0000,
  0x0088, 0x0010, 0x0089, 0x0000, 0x0085, 0x000d, 0x0094, 0x0000, 0x0000, 0x0000, 0x0000, 0x0010, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0a00, 0x0110, 0x0a01, 0x0010, 0x0005, 0x600b, 0x4001, 0x0004, 0x4d08, 0x0b15, 0x0000, 0x0011, 0x0000, 0x0000, 0x0000, 0x0000,
  0x8a08, 0x1919, 0x9200, 0x0001, 0x0a00, 0x0110, 0x0a01, 0x0010, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0303, 0x0303, 0x0101, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000
]

def sliceTable (m : Mode) (j : Fin 256) : Row :=
  ⟨(match m with | .u => slices_u | .v => slices_v | .w => slices_w).getD j.val 0, 0⟩

private theorem slice_u_00 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (0+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (0+j.val)) := by
  decide +kernel

private theorem slice_u_01 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (16+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (16+j.val)) := by
  decide +kernel

private theorem slice_u_02 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (32+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (32+j.val)) := by
  decide +kernel

private theorem slice_u_03 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (48+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (48+j.val)) := by
  decide +kernel

private theorem slice_u_04 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (64+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (64+j.val)) := by
  decide +kernel

private theorem slice_u_05 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (80+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (80+j.val)) := by
  decide +kernel

private theorem slice_u_06 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (96+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (96+j.val)) := by
  decide +kernel

private theorem slice_u_07 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (112+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (112+j.val)) := by
  decide +kernel

private theorem slice_u_08 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (128+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (128+j.val)) := by
  decide +kernel

private theorem slice_u_09 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (144+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (144+j.val)) := by
  decide +kernel

private theorem slice_u_10 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (160+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (160+j.val)) := by
  decide +kernel

private theorem slice_u_11 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (176+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (176+j.val)) := by
  decide +kernel

private theorem slice_u_12 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (192+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (192+j.val)) := by
  decide +kernel

private theorem slice_u_13 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (208+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (208+j.val)) := by
  decide +kernel

private theorem slice_u_14 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (224+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (224+j.val)) := by
  decide +kernel

private theorem slice_u_15 : ∀ j : Fin 16,
    sliceTable .u (Fin.ofNat 256 (240+j.val)) =
      packedSlice mask .u (Fin.ofNat 256 (240+j.val)) := by
  decide +kernel

private theorem slice_v_00 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (0+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (0+j.val)) := by
  decide +kernel

private theorem slice_v_01 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (16+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (16+j.val)) := by
  decide +kernel

private theorem slice_v_02 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (32+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (32+j.val)) := by
  decide +kernel

private theorem slice_v_03 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (48+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (48+j.val)) := by
  decide +kernel

private theorem slice_v_04 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (64+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (64+j.val)) := by
  decide +kernel

private theorem slice_v_05 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (80+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (80+j.val)) := by
  decide +kernel

private theorem slice_v_06 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (96+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (96+j.val)) := by
  decide +kernel

private theorem slice_v_07 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (112+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (112+j.val)) := by
  decide +kernel

private theorem slice_v_08 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (128+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (128+j.val)) := by
  decide +kernel

private theorem slice_v_09 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (144+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (144+j.val)) := by
  decide +kernel

private theorem slice_v_10 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (160+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (160+j.val)) := by
  decide +kernel

private theorem slice_v_11 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (176+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (176+j.val)) := by
  decide +kernel

private theorem slice_v_12 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (192+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (192+j.val)) := by
  decide +kernel

private theorem slice_v_13 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (208+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (208+j.val)) := by
  decide +kernel

private theorem slice_v_14 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (224+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (224+j.val)) := by
  decide +kernel

private theorem slice_v_15 : ∀ j : Fin 16,
    sliceTable .v (Fin.ofNat 256 (240+j.val)) =
      packedSlice mask .v (Fin.ofNat 256 (240+j.val)) := by
  decide +kernel

private theorem slice_w_00 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (0+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (0+j.val)) := by
  decide +kernel

private theorem slice_w_01 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (16+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (16+j.val)) := by
  decide +kernel

private theorem slice_w_02 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (32+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (32+j.val)) := by
  decide +kernel

private theorem slice_w_03 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (48+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (48+j.val)) := by
  decide +kernel

private theorem slice_w_04 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (64+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (64+j.val)) := by
  decide +kernel

private theorem slice_w_05 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (80+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (80+j.val)) := by
  decide +kernel

private theorem slice_w_06 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (96+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (96+j.val)) := by
  decide +kernel

private theorem slice_w_07 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (112+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (112+j.val)) := by
  decide +kernel

private theorem slice_w_08 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (128+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (128+j.val)) := by
  decide +kernel

private theorem slice_w_09 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (144+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (144+j.val)) := by
  decide +kernel

private theorem slice_w_10 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (160+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (160+j.val)) := by
  decide +kernel

private theorem slice_w_11 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (176+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (176+j.val)) := by
  decide +kernel

private theorem slice_w_12 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (192+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (192+j.val)) := by
  decide +kernel

private theorem slice_w_13 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (208+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (208+j.val)) := by
  decide +kernel

private theorem slice_w_14 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (224+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (224+j.val)) := by
  decide +kernel

private theorem slice_w_15 : ∀ j : Fin 16,
    sliceTable .w (Fin.ofNat 256 (240+j.val)) =
      packedSlice mask .w (Fin.ofNat 256 (240+j.val)) := by
  decide +kernel

theorem sliceTable_eq (m : Mode) : ∀ j : Fin 256,
    sliceTable m j = packedSlice mask m j := by
  cases m
  · apply all_of_blocks16 _ 16 (by decide)
    intro b
    fin_cases b
    · exact slice_u_00
    · exact slice_u_01
    · exact slice_u_02
    · exact slice_u_03
    · exact slice_u_04
    · exact slice_u_05
    · exact slice_u_06
    · exact slice_u_07
    · exact slice_u_08
    · exact slice_u_09
    · exact slice_u_10
    · exact slice_u_11
    · exact slice_u_12
    · exact slice_u_13
    · exact slice_u_14
    · exact slice_u_15
  · apply all_of_blocks16 _ 16 (by decide)
    intro b
    fin_cases b
    · exact slice_v_00
    · exact slice_v_01
    · exact slice_v_02
    · exact slice_v_03
    · exact slice_v_04
    · exact slice_v_05
    · exact slice_v_06
    · exact slice_v_07
    · exact slice_v_08
    · exact slice_v_09
    · exact slice_v_10
    · exact slice_v_11
    · exact slice_v_12
    · exact slice_v_13
    · exact slice_v_14
    · exact slice_v_15
  · apply all_of_blocks16 _ 16 (by decide)
    intro b
    fin_cases b
    · exact slice_w_00
    · exact slice_w_01
    · exact slice_w_02
    · exact slice_w_03
    · exact slice_w_04
    · exact slice_w_05
    · exact slice_w_06
    · exact slice_w_07
    · exact slice_w_08
    · exact slice_w_09
    · exact slice_w_10
    · exact slice_w_11
    · exact slice_w_12
    · exact slice_w_13
    · exact slice_w_14
    · exact slice_w_15

end Brent.Paper2.BinaryLift.DualCertificates.KM47
