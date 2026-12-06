import Brent.Paper2.BinaryLift.DualCertificates.AT47.Mask
import Brent.Paper2.BinaryLift.PackedDualCertificate

/-! Sixteen-bit slices of the existing dual mask. All lookup entries are checked against packedSlice of the original mask. -/
namespace Brent.Paper2.BinaryLift.DualCertificates.AT47
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def slices_u : Array Nat := #[
  0x0620, 0x0144, 0x0050, 0x0120, 0x0164, 0x046c, 0x0004, 0x0020, 0x0670, 0x0208, 0x0000, 0x0200, 0x0504, 0x0000, 0x002c, 0x0000,
  0x0002, 0x0ae0, 0x042d, 0x0512, 0x0590, 0x0669, 0x0510, 0x0590, 0x0bd9, 0x0649, 0x0ca9, 0x0b19, 0x0514, 0x0514, 0x0000, 0x0000,
  0x0014, 0x0500, 0x0050, 0x0300, 0x0044, 0x0000, 0x0104, 0x0000, 0x001a, 0x0000, 0x0020, 0x0019, 0x0410, 0x0100, 0x0010, 0x0000,
  0x0181, 0x0184, 0x03ad, 0x0c90, 0x075c, 0x0669, 0x0210, 0x0609, 0x041e, 0x0209, 0x0c89, 0x0019, 0x0090, 0x0388, 0x0018, 0x0000,
  0x0245, 0x0220, 0x0061, 0x0060, 0x02dc, 0x0000, 0x0011, 0x0000, 0x08ac, 0x0000, 0x0000, 0x0001, 0x0225, 0x0008, 0x000c, 0x0000,
  0x0025, 0x020d, 0x0011, 0x0228, 0x0030, 0x0551, 0x0228, 0x02a8, 0x062c, 0x088c, 0x0338, 0x0229, 0x0404, 0x020d, 0x0000, 0x0000,
  0x002c, 0x0200, 0x0028, 0x0310, 0x04cc, 0x0000, 0x078d, 0x0000, 0x002a, 0x0000, 0x0000, 0x0028, 0x013c, 0x0200, 0x0028, 0x0000,
  0x0000, 0x0101, 0x0020, 0x0060, 0x0200, 0x0010, 0x0028, 0x0000, 0x0022, 0x0000, 0x0228, 0x0020, 0x002c, 0x0000, 0x0020, 0x0000,
  0x0700, 0x0401, 0x0100, 0x0010, 0x0301, 0x0000, 0x0000, 0x0000, 0x0028, 0x0101, 0x0001, 0x0008, 0x0040, 0x0000, 0x0000, 0x0000,
  0x0040, 0x0401, 0x0031, 0x0000, 0x0411, 0x0311, 0x0000, 0x0000, 0x0111, 0x0000, 0x0110, 0x0000, 0x0649, 0x0040, 0x0008, 0x0000,
  0x0002, 0x0000, 0x0100, 0x0022, 0x0020, 0x0100, 0x0000, 0x0020, 0x0018, 0x0000, 0x0000, 0x0018, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0425, 0x0621, 0x0441, 0x0201, 0x02dd, 0x0211, 0x0038, 0x0010, 0x08b0, 0x0001, 0x0228, 0x0028, 0x0000, 0x0408, 0x0000, 0x0000,
  0x0431, 0x0aa0, 0x0355, 0x09c0, 0x0031, 0x0740, 0x0414, 0x0420, 0x0230, 0x0401, 0x0420, 0x0230, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0030, 0x0028, 0x0201, 0x0000, 0x0029, 0x0000, 0x0010, 0x0008, 0x0218, 0x08a9, 0x0008, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0023, 0x0000, 0x0011, 0x0032, 0x0030, 0x0000, 0x0010, 0x0020, 0x0008, 0x0000, 0x0020, 0x0008, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0028, 0x0410, 0x0008, 0x0028, 0x0000, 0x0008, 0x0008, 0x0208, 0x0888, 0x0008, 0x0000, 0x0000, 0x0000, 0x0000
]

private def slices_v : Array Nat := #[
  0x5838, 0x0ba0, 0x5a3a, 0x2800, 0x1b00, 0x2a2a, 0x0050, 0x0008, 0x0202, 0x190a, 0x210a, 0x003e, 0x0210, 0x0020, 0x0000, 0x0000,
  0x4402, 0x0000, 0x0000, 0x4402, 0x0000, 0x0000, 0x0000, 0x0000, 0x00cc, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0874, 0x0029, 0x100a, 0x0000, 0x085d, 0x0001, 0x1045, 0x0000, 0x0038, 0x0020, 0x0000, 0x0000, 0x00f3, 0x0022, 0x0011, 0x0000,
  0x0040, 0x0020, 0xa04a, 0x0020, 0x8858, 0xa00b, 0x08e0, 0x8028, 0xe57e, 0xa02b, 0xa8aa, 0xed6e, 0x02c0, 0x0838, 0x0259, 0x0000,
  0x1004, 0x2000, 0x5225, 0xc14a, 0x5a3a, 0x0aa0, 0x581a, 0x2802, 0x1e0f, 0x2000, 0x0220, 0x140e, 0x004e, 0x0002, 0x000c, 0x0000,
  0x5861, 0x3812, 0xa2da, 0x44b1, 0x5421, 0xa00b, 0x08a0, 0x5421, 0x19f1, 0x0000, 0x78a6, 0x18e0, 0x00d0, 0x0000, 0x00c1, 0x0000,
  0x0210, 0x0003, 0x1815, 0x1090, 0x085d, 0x102b, 0x0000, 0x0000, 0x0003, 0x0002, 0x0000, 0x0000, 0x0300, 0x0200, 0x0000, 0x0000,
  0x0008, 0x100a, 0x0008, 0x1008, 0x0852, 0x0000, 0x0040, 0x0022, 0x0812, 0x0020, 0xa00a, 0x0000, 0x0008, 0x0008, 0x0000, 0x0000,
  0x0108, 0x008d, 0x1508, 0x1047, 0x010b, 0x1620, 0x0046, 0x0002, 0x0202, 0x0100, 0x0220, 0x0002, 0x0043, 0x000e, 0x0000, 0x0000,
  0x0111, 0x1872, 0x1008, 0x2864, 0x0998, 0x1a0a, 0x0068, 0x0028, 0x1023, 0xa00b, 0x08a0, 0x1023, 0x0210, 0x0068, 0x0000, 0x0000,
  0x1901, 0x0b04, 0x0802, 0x800a, 0x024a, 0x102b, 0x1042, 0x100a, 0x0029, 0x1002, 0x100a, 0x0000, 0x0227, 0x0802, 0x0000, 0x0000,
  0x0000, 0x1002, 0x0000, 0x1008, 0x0000, 0x0000, 0x0000, 0x0000, 0x0812, 0x0020, 0xa00a, 0x0002, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000
]

private def slices_w : Array Nat := #[
  0x0000, 0x0f24, 0x0800, 0x0ea5, 0x1845, 0x2827, 0x0040, 0x0002, 0x0612, 0x1136, 0x0000, 0x023f, 0x0215, 0x0428, 0x0005, 0x0000,
  0x0000, 0x0009, 0x0100, 0x0100, 0x0000, 0x0000, 0x0100, 0x0100, 0x0000, 0x0000, 0x0009, 0x0000, 0x0000, 0x0000, 0x0009, 0x0000,
  0x5072, 0x3004, 0x0051, 0x0116, 0x5111, 0x3303, 0x1051, 0x1000, 0x0000, 0x0000, 0x0000, 0x0011, 0x0044, 0x0000, 0x0000, 0x0000,
  0x4220, 0x0f24, 0x0900, 0x6fb4, 0x6110, 0x2fca, 0x5955, 0x1440, 0x0900, 0x5000, 0x0900, 0x2c50, 0x0000, 0x0f24, 0x0900, 0x0fb4,
  0x0104, 0x39d8, 0x5905, 0x5958, 0x0050, 0x0434, 0x1008, 0x0020, 0x0008, 0x0534, 0x0900, 0x01f0, 0x0955, 0x0282, 0x005c, 0x0008,
  0x41b9, 0x0426, 0x0400, 0x0024, 0x110e, 0x0dd9, 0x5905, 0x5d4c, 0x0100, 0x0004, 0x0098, 0x0d43, 0x0d93, 0x0426, 0x0499, 0x0024,
  0x0136, 0x0322, 0x0014, 0x0030, 0x001d, 0x0020, 0x0010, 0x0008, 0x1000, 0x3001, 0x0000, 0x0014, 0x002c, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0592, 0x0000, 0x340f, 0x0110, 0x0280, 0x0050, 0x0000, 0x0000, 0x0000, 0x0000, 0x0110, 0x000a, 0x0400, 0x0000, 0x0400,
  0x101a, 0x39d8, 0x204a, 0x2017, 0x0000, 0x0420, 0x1048, 0x0002, 0x0215, 0x0520, 0x0024, 0x0000, 0x002c, 0x0000, 0x0000, 0x0000,
  0x0b01, 0x0b22, 0x0008, 0x22f4, 0x1013, 0x2dca, 0x204a, 0x0410, 0x0011, 0x1020, 0x0000, 0x043a, 0x0926, 0x0208, 0x0000, 0x0200,
  0x1121, 0x36fc, 0x1002, 0x05b8, 0x0000, 0x1120, 0x0050, 0x0000, 0x0003, 0x1012, 0x0000, 0x2007, 0x06e1, 0x0000, 0x0000, 0x0008,
  0x0000, 0x0d02, 0x0000, 0x0408, 0x0100, 0x0200, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0100, 0x000a, 0x0400, 0x0000, 0x0400,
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

end Brent.Paper2.BinaryLift.DualCertificates.AT47
