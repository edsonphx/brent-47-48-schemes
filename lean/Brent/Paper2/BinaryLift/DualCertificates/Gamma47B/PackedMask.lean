import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.Mask
import Brent.Paper2.BinaryLift.PackedDualCertificate

/-! Sixteen-bit slices of the existing dual mask. All lookup entries are checked against packedSlice of the original mask. -/
namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def slices_u : Array Nat := #[
  0x0565, 0x0231, 0x06a6, 0x0103, 0x040a, 0x071b, 0x061a, 0x0727, 0x0587, 0x000c, 0x0722, 0x016b, 0x00fb, 0x00a5, 0x000b, 0x000b,
  0x0267, 0x02e7, 0x0127, 0x0070, 0x0352, 0x061c, 0x001b, 0x0002, 0x02ff, 0x06a4, 0x060e, 0x0018, 0x000c, 0x0080, 0x0008, 0x005a,
  0x074e, 0x002b, 0x0765, 0x0462, 0x00fc, 0x00bc, 0x0054, 0x002c, 0x0135, 0x0006, 0x0006, 0x0007, 0x000a, 0x0008, 0x0011, 0x001d,
  0x00f4, 0x000e, 0x0063, 0x00e7, 0x027c, 0x00ee, 0x0038, 0x0242, 0x038c, 0x000e, 0x00aa, 0x0325, 0x0000, 0x0000, 0x0064, 0x006a,
  0x0306, 0x0162, 0x0058, 0x02da, 0x0055, 0x0234, 0x00b9, 0x028e, 0x031a, 0x010c, 0x0308, 0x025f, 0x017e, 0x0100, 0x0100, 0x01c0,
  0x01e2, 0x0112, 0x0202, 0x0121, 0x0238, 0x0029, 0x0123, 0x0101, 0x0123, 0x0008, 0x0001, 0x0130, 0x001c, 0x0010, 0x0018, 0x0029,
  0x031a, 0x0104, 0x0316, 0x0101, 0x0199, 0x0149, 0x007c, 0x0019, 0x0322, 0x0000, 0x0111, 0x0013, 0x0113, 0x0100, 0x0076, 0x002b,
  0x0030, 0x0011, 0x0007, 0x0102, 0x0039, 0x0000, 0x0071, 0x0000, 0x0318, 0x0101, 0x0010, 0x0203, 0x0100, 0x0001, 0x0010, 0x0118,
  0x0030, 0x0000, 0x0120, 0x0111, 0x0009, 0x0117, 0x0110, 0x0002, 0x0010, 0x0100, 0x0107, 0x0102, 0x001b, 0x0000, 0x0016, 0x0013,
  0x0050, 0x0020, 0x0110, 0x0030, 0x0000, 0x0000, 0x0000, 0x0000, 0x0010, 0x0000, 0x001a, 0x0013, 0x001a, 0x000a, 0x0013, 0x0003,
  0x0027, 0x0004, 0x0000, 0x0110, 0x0179, 0x0149, 0x000b, 0x0008, 0x0003, 0x0000, 0x0013, 0x0000, 0x0015, 0x0000, 0x0002, 0x0003,
  0x0131, 0x0000, 0x0121, 0x0010, 0x0009, 0x0101, 0x0100, 0x0002, 0x0112, 0x0003, 0x0111, 0x0003, 0x0000, 0x0000, 0x0003, 0x0013,
  0x0000, 0x0214, 0x0023, 0x0220, 0x0001, 0x0242, 0x0013, 0x0020, 0x0000, 0x0000, 0x0239, 0x0200, 0x0002, 0x000b, 0x0001, 0x0008,
  0x0000, 0x0030, 0x0000, 0x0000, 0x0002, 0x0000, 0x0000, 0x0002, 0x0003, 0x0003, 0x0013, 0x0003, 0x0010, 0x0000, 0x0003, 0x0010,
  0x0030, 0x0000, 0x0030, 0x0010, 0x0003, 0x0000, 0x0001, 0x0002, 0x0000, 0x0000, 0x0003, 0x0000, 0x0001, 0x0000, 0x0002, 0x0003,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0001, 0x0000, 0x0001, 0x0000, 0x0003, 0x0003, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000
]

private def slices_v : Array Nat := #[
  0x0c03, 0x0087, 0x188e, 0x0169, 0xddd0, 0x0d61, 0xd4b2, 0x0061, 0xa427, 0xa880, 0x7d60, 0x2add, 0x4541, 0x1081, 0x3a05, 0x4f65,
  0x0476, 0x003e, 0x10eb, 0x009d, 0x6003, 0x1109, 0x1423, 0x691b, 0xac73, 0xa80c, 0x670f, 0x2bd5, 0x1355, 0x1200, 0x6f41, 0x4f4b,
  0x041f, 0x144a, 0x00c7, 0x0008, 0x001c, 0x011e, 0x0044, 0x0015, 0x000f, 0x001f, 0x0106, 0x001c, 0x0432, 0x0001, 0x0148, 0x0004,
  0x0044, 0x000c, 0x0010, 0x0010, 0x0ded, 0x046f, 0x045b, 0x0454, 0x009a, 0x0039, 0x121a, 0x0013, 0x0337, 0x1204, 0x0023, 0x10ef,
  0x4bc8, 0x30a1, 0x4250, 0x4f12, 0x04fe, 0x0117, 0x11df, 0x0040, 0x0b96, 0x0000, 0x3ec0, 0x0272, 0x2771, 0x0020, 0x03e4, 0x2986,
  0x4dab, 0x2217, 0x590f, 0x122e, 0x04ac, 0x003c, 0x00f8, 0x1005, 0x0066, 0x0002, 0x1009, 0x0029, 0x0011, 0x0001, 0x0048, 0x0068,
  0x022f, 0x0012, 0x001c, 0x001e, 0x041e, 0x1448, 0x00c4, 0x0008, 0x0002, 0x0000, 0x0000, 0x0011, 0x0011, 0x0000, 0x0048, 0x001a,
  0x0028, 0x0002, 0x0001, 0x0018, 0x0044, 0x000c, 0x0010, 0x0010, 0x000b, 0x0002, 0x0008, 0x0000, 0x0001, 0x0003, 0x0000, 0x0010,
  0x0875, 0x0070, 0x0b46, 0x05e1, 0x0442, 0x0d41, 0x0920, 0x0021, 0x08fd, 0x0190, 0x0951, 0x0129, 0x00d0, 0x0050, 0x0010, 0x0090,
  0x0056, 0x1003, 0x0065, 0x1010, 0x002a, 0x1013, 0x0001, 0x0019, 0x00da, 0x0002, 0x1013, 0x1098, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0005, 0x0000, 0x0005, 0x0004, 0x0001, 0x0003, 0x0001, 0x0001, 0x0001, 0x0002, 0x0003, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000
]

private def slices_w : Array Nat := #[
  0xf9ab, 0x0147, 0xc906, 0x080c, 0x0850, 0x85e8, 0x9cb8, 0x2a56, 0x9438, 0xc800, 0x9571, 0xce35, 0x6454, 0x4f00, 0x9450, 0x0350,
  0xddfc, 0x85d7, 0x1e0b, 0x86ae, 0x198b, 0x0147, 0xd905, 0x080c, 0xdca0, 0xfc00, 0xc541, 0xcb80, 0x3064, 0x4f90, 0xc490, 0x0300,
  0x2385, 0x1727, 0x8ff5, 0x4b3b, 0x1ab1, 0x1000, 0x4046, 0x0004, 0x4420, 0x0000, 0x1003, 0x0000, 0x0002, 0x0000, 0x0000, 0x0000,
  0xda70, 0xdd60, 0xb0b3, 0x8772, 0x1fcc, 0xd230, 0x80f1, 0x8110, 0x1010, 0x3400, 0x00f0, 0x0010, 0xa400, 0x0000, 0x0000, 0x0000,
  0x1062, 0x8978, 0xc170, 0x0051, 0x197c, 0x7812, 0x5cd5, 0xc553, 0xd169, 0x5d0d, 0x1418, 0x8509, 0x0442, 0x9402, 0x000d, 0x0000,
  0x3c87, 0x030f, 0x01be, 0xcc7d, 0x1062, 0x8979, 0xc140, 0x0051, 0x0005, 0x000a, 0x0011, 0x0005, 0x048c, 0x0002, 0x0005, 0x0000,
  0x1801, 0x811b, 0x005d, 0xc0bd, 0x981e, 0x0001, 0x4060, 0x0040, 0x0000, 0x0001, 0x0030, 0x0000, 0x0020, 0x0000, 0x0000, 0x0000,
  0x3104, 0x2302, 0x0030, 0x0529, 0x80c8, 0x0001, 0x0010, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0da9, 0x0014, 0x0105, 0x0900, 0xf703, 0x09cb, 0x353f, 0x9308, 0x0e6c, 0x0004, 0x0038, 0x0565, 0x0000, 0x0000, 0x0000, 0x0000,
  0x04e6, 0x0733, 0x0005, 0x0990, 0x0da9, 0x0014, 0x0105, 0x0900, 0x0000, 0x0000, 0x0000, 0x0000, 0x0c2a, 0x0000, 0x0000, 0x0000,
  0x05f5, 0x0620, 0x000d, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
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

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
