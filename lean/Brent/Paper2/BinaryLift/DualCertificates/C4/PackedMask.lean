import Brent.Paper2.BinaryLift.DualCertificates.C4.Mask
import Brent.Paper2.BinaryLift.PackedDualCertificate

/-! Sixteen-bit slices of the existing dual mask. All lookup entries are checked against packedSlice of the original mask. -/
namespace Brent.Paper2.BinaryLift.DualCertificates.C4
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private def slices_u : Array Nat := #[
  0x00fd, 0x0090, 0x0071, 0x0024, 0x00db, 0x0005, 0x001a, 0x0047, 0x0064, 0x00ad, 0x000e, 0x0032, 0x0044, 0x007d, 0x0049, 0x0025,
  0x0021, 0x0048, 0x0056, 0x00f0, 0x0018, 0x008b, 0x0066, 0x0007, 0x0031, 0x002d, 0x00a9, 0x0005, 0x001b, 0x0005, 0x008b, 0x0087,
  0x00e0, 0x00f1, 0x00a0, 0x00d0, 0x0008, 0x0015, 0x0000, 0x0005, 0x0067, 0x0006, 0x0048, 0x0066, 0x0027, 0x0006, 0x0001, 0x0022,
  0x00b0, 0x00b4, 0x00b0, 0x0015, 0x0000, 0x0041, 0x0005, 0x0050, 0x0051, 0x0040, 0x0008, 0x0001, 0x0041, 0x0001, 0x0005, 0x0040,
  0x00c4, 0x0023, 0x002a, 0x00c5, 0x004d, 0x003d, 0x00a3, 0x0053, 0x0047, 0x0073, 0x004a, 0x0010, 0x0052, 0x0040, 0x0042, 0x0010,
  0x0058, 0x00a3, 0x00c5, 0x0090, 0x008d, 0x0039, 0x0050, 0x0003, 0x0046, 0x0015, 0x0043, 0x0011, 0x0030, 0x0041, 0x0003, 0x0010,
  0x0014, 0x00b7, 0x0054, 0x0051, 0x0040, 0x0071, 0x0044, 0x0012, 0x0046, 0x0041, 0x0042, 0x0000, 0x0013, 0x0010, 0x0003, 0x0000,
  0x0011, 0x0000, 0x0011, 0x0033, 0x0010, 0x0002, 0x0010, 0x0030, 0x0002, 0x0003, 0x0003, 0x0010, 0x0002, 0x0012, 0x0003, 0x0010,
  0x0044, 0x0004, 0x0011, 0x0051, 0x0047, 0x0047, 0x0017, 0x0011, 0x001f, 0x005d, 0x000a, 0x0017, 0x0017, 0x0046, 0x0002, 0x0004,
  0x0004, 0x0055, 0x0051, 0x0051, 0x0040, 0x0054, 0x0011, 0x0011, 0x004b, 0x001d, 0x0002, 0x0016, 0x0004, 0x0005, 0x0001, 0x0005,
  0x0011, 0x0011, 0x0011, 0x0011, 0x0012, 0x0017, 0x0013, 0x0011, 0x0007, 0x0001, 0x0006, 0x0011, 0x0002, 0x0011, 0x0012, 0x0010,
  0x0040, 0x0051, 0x0040, 0x0000, 0x0000, 0x0010, 0x0004, 0x0000, 0x004a, 0x0007, 0x0006, 0x0004, 0x0000, 0x0000, 0x0000, 0x0000,
  0x0001, 0x0032, 0x0041, 0x00c1, 0x0016, 0x0024, 0x0012, 0x0011, 0x0014, 0x0059, 0x0048, 0x0089, 0x0013, 0x0006, 0x0013, 0x0011,
  0x0000, 0x0000, 0x0000, 0x0011, 0x0000, 0x0000, 0x0000, 0x0011, 0x0014, 0x0011, 0x0005, 0x0010, 0x0000, 0x0010, 0x0000, 0x0011,
  0x0041, 0x0041, 0x0001, 0x00d0, 0x0012, 0x0013, 0x0016, 0x0000, 0x004a, 0x0012, 0x0016, 0x0012, 0x0013, 0x0000, 0x0002, 0x0000,
  0x0040, 0x0040, 0x0040, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0046, 0x0000, 0x0012, 0x0013, 0x0000, 0x0000, 0x0010, 0x0001
]

private def slices_v : Array Nat := #[
  0x5483, 0x4e74, 0x57a1, 0x37d8, 0x0131, 0x457f, 0x0718, 0x3737, 0x071e, 0x3ff3, 0x20a2, 0x952a, 0x514e, 0x062b, 0x12ef, 0xb203,
  0x0000, 0x1070, 0x0012, 0x0080, 0x5501, 0x4582, 0x5513, 0x0073, 0xcff4, 0x4894, 0xcff1, 0xc305, 0x55d6, 0x1184, 0x55f2, 0x0006,
  0x0351, 0x0348, 0x0062, 0x0019, 0x1130, 0x1715, 0x494a, 0x0007, 0xb575, 0x0b27, 0x6c01, 0x0b06, 0x0305, 0x1307, 0x0008, 0x0303,
  0x0021, 0x0002, 0x0010, 0x0000, 0x0037, 0x0032, 0x0001, 0x0000, 0x4b00, 0x1303, 0x111f, 0x1000, 0x0002, 0x0001, 0x0003, 0x0000,
  0x04e9, 0x1e4d, 0x07cb, 0x67ee, 0x5483, 0x4e74, 0x57a1, 0x37d8, 0x310a, 0x7330, 0xc000, 0xe7b1, 0x5172, 0x24c1, 0x9400, 0x34b0,
  0x000f, 0x107c, 0x001d, 0x0083, 0x0000, 0x1070, 0x0012, 0x0080, 0x0007, 0x0013, 0x0002, 0x0005, 0x0024, 0x0001, 0x0000, 0x0005,
  0xc935, 0xca06, 0x9a63, 0x5356, 0x0351, 0x0348, 0x0062, 0x0019, 0xca7d, 0x1158, 0x1074, 0x0004, 0x0019, 0x0131, 0x0011, 0x0008,
  0x001d, 0x006d, 0x002c, 0x5036, 0x0021, 0x0002, 0x0010, 0x0000, 0x0000, 0x0001, 0x0002, 0x1000, 0x0000, 0x0000, 0x0002, 0x0002,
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
  0xe2b5, 0xffa1, 0x51a2, 0x7968, 0x03fa, 0x6eb6, 0x522a, 0x460d, 0x1bfc, 0xe3ce, 0x2bef, 0x0202, 0xda8d, 0x8688, 0x1027, 0x8800,
  0x0cd0, 0xd0e4, 0xbb00, 0x0000, 0x57c6, 0x4582, 0x5582, 0x7728, 0x7d70, 0x0d00, 0x5570, 0x0700, 0x7052, 0x0000, 0x5f70, 0x0d00,
  0xb7a9, 0xaac4, 0x3ba0, 0x404a, 0x0139, 0x0314, 0x0147, 0x0000, 0xbb73, 0xba23, 0x0520, 0x0e40, 0x2130, 0x0500, 0x0440, 0x0100,
  0x6651, 0x5632, 0x0410, 0x0400, 0x0434, 0x0031, 0x0000, 0x0000, 0x0700, 0x0300, 0x0000, 0x0100, 0x0e00, 0x0000, 0x0100, 0x0000,
  0x2857, 0x111c, 0x002a, 0x018f, 0x9aa0, 0x9a69, 0x30af, 0xa8dd, 0x1bcc, 0x0aee, 0xe8ff, 0x0022, 0xd3d2, 0xab88, 0x1e78, 0x4c00,
  0xab0d, 0x0749, 0x9907, 0x0007, 0x0266, 0x1022, 0x0022, 0x0088, 0x0000, 0x0000, 0x0000, 0x0000, 0x0022, 0x0000, 0x0000, 0x0000,
  0x7195, 0x004e, 0x0d0b, 0x93a0, 0x7799, 0x2545, 0x077c, 0x0000, 0x2239, 0x013e, 0x0000, 0x0107, 0x060c, 0x0000, 0x010b, 0x0107,
  0x0213, 0xc428, 0x000f, 0x0007, 0x0049, 0x001e, 0x0002, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0808, 0x0000, 0x0008, 0x0000,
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

end Brent.Paper2.BinaryLift.DualCertificates.C4
