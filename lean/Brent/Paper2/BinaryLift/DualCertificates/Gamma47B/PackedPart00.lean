import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedFactors
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedMask

namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem word_00_u :
    packedWordWith packedPoint sliceTable 0 .u = 0 := by
  decide +kernel

private theorem word_00_v :
    packedWordWith packedPoint sliceTable 0 .v = 0 := by
  decide +kernel

private theorem word_00_w :
    packedWordWith packedPoint sliceTable 0 .w = 0 := by
  decide +kernel

theorem packedTerm00 (m : Mode) : packedWordWith packedPoint sliceTable 0 m = 0 := by
  cases m
  · exact word_00_u
  · exact word_00_v
  · exact word_00_w

private theorem word_01_u :
    packedWordWith packedPoint sliceTable 1 .u = 0 := by
  decide +kernel

private theorem word_01_v :
    packedWordWith packedPoint sliceTable 1 .v = 0 := by
  decide +kernel

private theorem word_01_w :
    packedWordWith packedPoint sliceTable 1 .w = 0 := by
  decide +kernel

theorem packedTerm01 (m : Mode) : packedWordWith packedPoint sliceTable 1 m = 0 := by
  cases m
  · exact word_01_u
  · exact word_01_v
  · exact word_01_w

private theorem word_02_u :
    packedWordWith packedPoint sliceTable 2 .u = 0 := by
  decide +kernel

private theorem word_02_v :
    packedWordWith packedPoint sliceTable 2 .v = 0 := by
  decide +kernel

private theorem word_02_w :
    packedWordWith packedPoint sliceTable 2 .w = 0 := by
  decide +kernel

theorem packedTerm02 (m : Mode) : packedWordWith packedPoint sliceTable 2 m = 0 := by
  cases m
  · exact word_02_u
  · exact word_02_v
  · exact word_02_w

private theorem word_03_u :
    packedWordWith packedPoint sliceTable 3 .u = 0 := by
  decide +kernel

private theorem word_03_v :
    packedWordWith packedPoint sliceTable 3 .v = 0 := by
  decide +kernel

private theorem word_03_w :
    packedWordWith packedPoint sliceTable 3 .w = 0 := by
  decide +kernel

theorem packedTerm03 (m : Mode) : packedWordWith packedPoint sliceTable 3 m = 0 := by
  cases m
  · exact word_03_u
  · exact word_03_v
  · exact word_03_w

private theorem word_04_u :
    packedWordWith packedPoint sliceTable 4 .u = 0 := by
  decide +kernel

private theorem word_04_v :
    packedWordWith packedPoint sliceTable 4 .v = 0 := by
  decide +kernel

private theorem word_04_w :
    packedWordWith packedPoint sliceTable 4 .w = 0 := by
  decide +kernel

theorem packedTerm04 (m : Mode) : packedWordWith packedPoint sliceTable 4 m = 0 := by
  cases m
  · exact word_04_u
  · exact word_04_v
  · exact word_04_w

private theorem word_05_u :
    packedWordWith packedPoint sliceTable 5 .u = 0 := by
  decide +kernel

private theorem word_05_v :
    packedWordWith packedPoint sliceTable 5 .v = 0 := by
  decide +kernel

private theorem word_05_w :
    packedWordWith packedPoint sliceTable 5 .w = 0 := by
  decide +kernel

theorem packedTerm05 (m : Mode) : packedWordWith packedPoint sliceTable 5 m = 0 := by
  cases m
  · exact word_05_u
  · exact word_05_v
  · exact word_05_w

private theorem word_06_u :
    packedWordWith packedPoint sliceTable 6 .u = 0 := by
  decide +kernel

private theorem word_06_v :
    packedWordWith packedPoint sliceTable 6 .v = 0 := by
  decide +kernel

private theorem word_06_w :
    packedWordWith packedPoint sliceTable 6 .w = 0 := by
  decide +kernel

theorem packedTerm06 (m : Mode) : packedWordWith packedPoint sliceTable 6 m = 0 := by
  cases m
  · exact word_06_u
  · exact word_06_v
  · exact word_06_w

private theorem word_07_u :
    packedWordWith packedPoint sliceTable 7 .u = 0 := by
  decide +kernel

private theorem word_07_v :
    packedWordWith packedPoint sliceTable 7 .v = 0 := by
  decide +kernel

private theorem word_07_w :
    packedWordWith packedPoint sliceTable 7 .w = 0 := by
  decide +kernel

theorem packedTerm07 (m : Mode) : packedWordWith packedPoint sliceTable 7 m = 0 := by
  cases m
  · exact word_07_u
  · exact word_07_v
  · exact word_07_w

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
