import Brent.Paper2.BinaryLift.DualCertificates.C3.Mask
import Brent.Paper2.BinaryLift.PackedDualCertificate

/-! Sixteen-bit slices of the existing dual mask. All lookup entries are checked against packedSlice of the original mask. -/
namespace Brent.Paper2.BinaryLift.DualCertificates.C3
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def slices_u : Array Nat := #[
  0x0024, 0x0060, 0x0015, 0x0015, 0x004d, 0x000a, 0x0057, 0x0056, 0x0041, 0x0017, 0x001c, 0x0020, 0x0027, 0x0015, 0x0006, 0x0072,
  0x0011, 0x0077, 0x0002, 0x0000, 0x0014, 0x007a, 0x0023, 0x0001, 0x0030, 0x0052, 0x002a, 0x0001, 0x0000, 0x0000, 0x0006, 0x0025,
  0x0073, 0x0064, 0x0051, 0x0033, 0x0035, 0x0045, 0x0012, 0x0031, 0x0035, 0x0023, 0x0032, 0x0021, 0x0025, 0x0000, 0x0004, 0x0013,
  0x0015, 0x0011, 0x0002, 0x0002, 0x005f, 0x0011, 0x002a, 0x0025, 0x003b, 0x0039, 0x0023, 0x0021, 0x0002, 0x0000, 0x0006, 0x0023,
  0x0062, 0x0004, 0x0066, 0x0053, 0x0028, 0x0040, 0x0066, 0x0034, 0x0069, 0x0079, 0x0066, 0x0068, 0x0000, 0x003d, 0x0000, 0x0031,
  0x0000, 0x0022, 0x0000, 0x0000, 0x0008, 0x002e, 0x0001, 0x0004, 0x006e, 0x006e, 0x0001, 0x0062, 0x000d, 0x0040, 0x0000, 0x0000,
  0x0066, 0x0000, 0x0066, 0x0062, 0x0062, 0x000a, 0x0064, 0x002f, 0x0023, 0x000a, 0x0007, 0x0003, 0x0042, 0x0000, 0x0004, 0x0005,
  0x0012, 0x0030, 0x0000, 0x0026, 0x0023, 0x0004, 0x0000, 0x0062, 0x0020, 0x0062, 0x0004, 0x0000, 0x0054, 0x0010, 0x0004, 0x0044,
  0x0047, 0x0001, 0x0013, 0x0072, 0x007c, 0x0017, 0x0039, 0x0021, 0x0067, 0x0039, 0x0035, 0x005e, 0x0017, 0x003e, 0x0002, 0x0022,
  0x0077, 0x0000, 0x0002, 0x0002, 0x007b, 0x000c, 0x002b, 0x0025, 0x001f, 0x0035, 0x0026, 0x0043, 0x0027, 0x0011, 0x0002, 0x0027,
  0x0023, 0x0002, 0x0011, 0x0022, 0x0032, 0x002f, 0x0011, 0x0023, 0x0013, 0x0001, 0x0076, 0x0000, 0x0021, 0x002e, 0x0000, 0x0044,
  0x0050, 0x0007, 0x0020, 0x0056, 0x0000, 0x0077, 0x0008, 0x0061, 0x000c, 0x0002, 0x0004, 0x0024, 0x0000, 0x0003, 0x0002, 0x0006,
  0x0064, 0x0001, 0x0022, 0x0000, 0x0045, 0x001f, 0x0021, 0x0000, 0x0000, 0x002c, 0x0001, 0x002e, 0x0021, 0x0023, 0x0020, 0x0046,
  0x0020, 0x0042, 0x0000, 0x0062, 0x0005, 0x0025, 0x000c, 0x0020, 0x0021, 0x0001, 0x0008, 0x0020, 0x000d, 0x0024, 0x0004, 0x0066,
  0x0012, 0x0062, 0x0022, 0x0000, 0x0026, 0x002a, 0x0021, 0x0000, 0x0004, 0x0020, 0x0001, 0x0002, 0x0004, 0x002a, 0x0021, 0x0004,
  0x0003, 0x0000, 0x0022, 0x0004, 0x0033, 0x0004, 0x0022, 0x0041, 0x0023, 0x0022, 0x0026, 0x0000, 0x0004, 0x0002, 0x0004, 0x0024
]

private def slices_v : Array Nat := #[
  0x870e, 0x190a, 0x0505, 0x0015, 0xb28d, 0x3d0c, 0x5723, 0x8f4e, 0xa75d, 0x271d, 0x5168, 0x024e, 0x3725, 0x1a11, 0x4000, 0x025e,
  0xc7d4, 0x6c22, 0xd35a, 0x2fdc, 0xc6c8, 0x5d63, 0x821f, 0x04c1, 0x8768, 0x88e7, 0x865e, 0x5360, 0x0349, 0xdd00, 0x0b0b, 0x3b0d,
  0x1349, 0x0816, 0x0051, 0x8881, 0x710f, 0xbfa4, 0x2051, 0x0279, 0x4b24, 0x1221, 0x8fd1, 0x1900, 0xe3a5, 0x2511, 0xa0cf, 0xfec2,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0339, 0x5663, 0x2b08, 0x0040, 0x0a38, 0x1178, 0x2003, 0x1110, 0x2020, 0x4510, 0x0000, 0x0000,
  0x4a8e, 0x008a, 0x0505, 0x0915, 0x870e, 0x190a, 0x0505, 0x0015, 0x060e, 0x031b, 0x0505, 0x0100, 0x0180, 0x0391, 0x0000, 0x0015,
  0x3655, 0x40a7, 0xd850, 0x25c4, 0xc7d4, 0x6c22, 0xd35a, 0x2fdc, 0xa1fe, 0xd3bc, 0x871e, 0x383d, 0x1605, 0x7510, 0x5000, 0xa31b,
  0x1b54, 0x6007, 0x0054, 0x2950, 0x1349, 0x0816, 0x0051, 0x8881, 0x0131, 0x00b2, 0x0410, 0x0330, 0x00c0, 0x0020, 0x0000, 0x3481,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000
]

private def slices_w : Array Nat := #[
  0x335c, 0x88c3, 0x9bbd, 0x8fb3, 0xa308, 0x1440, 0x8d80, 0x0010, 0x17e7, 0xbbd1, 0x13e5, 0x20a2, 0x3472, 0x1330, 0x4440, 0x0191,
  0xd2e0, 0x4666, 0x8649, 0xd55c, 0x044d, 0x0b22, 0x1fbd, 0x0299, 0xf92d, 0xdd5d, 0x25bb, 0xe22a, 0xa824, 0x800a, 0x2837, 0x2755,
  0x76dd, 0xc012, 0x5132, 0x4091, 0x24c6, 0x13a0, 0xc4c5, 0xd428, 0x3d31, 0x97a1, 0xa420, 0x8d2a, 0x8a31, 0xf070, 0x9110, 0xd428,
  0x0430, 0x0420, 0x0000, 0x0350, 0x2b10, 0x1330, 0x02a0, 0x0000, 0x2a50, 0x0170, 0x2020, 0x0140, 0x0a20, 0x1440, 0x2020, 0x0000,
  0xa6cc, 0x0333, 0x85dd, 0x0333, 0xa288, 0x0000, 0x0000, 0x3003, 0x3e7c, 0x2311, 0x0554, 0x0029, 0x0020, 0x0000, 0x0001, 0x0010,
  0x9803, 0x8562, 0x1f9b, 0x8fc0, 0xafd5, 0x0b22, 0x01dd, 0x039a, 0xa7d8, 0x96d1, 0x34b9, 0x08a4, 0x7a45, 0xa9a9, 0x6276, 0x8754,
  0x81d2, 0x0222, 0x0027, 0x0010, 0x0f6d, 0x2b00, 0x105d, 0x9280, 0x0919, 0x0811, 0x8400, 0x00a9, 0x8011, 0x800a, 0x0002, 0x0080,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000,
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

end Brent.Paper2.BinaryLift.DualCertificates.C3
