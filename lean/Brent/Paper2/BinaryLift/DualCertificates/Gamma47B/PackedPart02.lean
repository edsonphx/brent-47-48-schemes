import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedFactors
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedMask

namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem word_16_u :
    packedWordWith packedPoint sliceTable 16 .u = 0 := by
  decide +kernel

private theorem word_16_v :
    packedWordWith packedPoint sliceTable 16 .v = 0 := by
  decide +kernel

private theorem word_16_w :
    packedWordWith packedPoint sliceTable 16 .w = 0 := by
  decide +kernel

theorem packedTerm16 (m : Mode) : packedWordWith packedPoint sliceTable 16 m = 0 := by
  cases m
  · exact word_16_u
  · exact word_16_v
  · exact word_16_w

private theorem word_17_u :
    packedWordWith packedPoint sliceTable 17 .u = 0 := by
  decide +kernel

private theorem word_17_v :
    packedWordWith packedPoint sliceTable 17 .v = 0 := by
  decide +kernel

private theorem word_17_w :
    packedWordWith packedPoint sliceTable 17 .w = 0 := by
  decide +kernel

theorem packedTerm17 (m : Mode) : packedWordWith packedPoint sliceTable 17 m = 0 := by
  cases m
  · exact word_17_u
  · exact word_17_v
  · exact word_17_w

private theorem word_18_u :
    packedWordWith packedPoint sliceTable 18 .u = 0 := by
  decide +kernel

private theorem word_18_v :
    packedWordWith packedPoint sliceTable 18 .v = 0 := by
  decide +kernel

private theorem word_18_w :
    packedWordWith packedPoint sliceTable 18 .w = 0 := by
  decide +kernel

theorem packedTerm18 (m : Mode) : packedWordWith packedPoint sliceTable 18 m = 0 := by
  cases m
  · exact word_18_u
  · exact word_18_v
  · exact word_18_w

private theorem word_19_u :
    packedWordWith packedPoint sliceTable 19 .u = 0 := by
  decide +kernel

private theorem word_19_v :
    packedWordWith packedPoint sliceTable 19 .v = 0 := by
  decide +kernel

private theorem word_19_w :
    packedWordWith packedPoint sliceTable 19 .w = 0 := by
  decide +kernel

theorem packedTerm19 (m : Mode) : packedWordWith packedPoint sliceTable 19 m = 0 := by
  cases m
  · exact word_19_u
  · exact word_19_v
  · exact word_19_w

private theorem word_20_u :
    packedWordWith packedPoint sliceTable 20 .u = 0 := by
  decide +kernel

private theorem word_20_v :
    packedWordWith packedPoint sliceTable 20 .v = 0 := by
  decide +kernel

private theorem word_20_w :
    packedWordWith packedPoint sliceTable 20 .w = 0 := by
  decide +kernel

theorem packedTerm20 (m : Mode) : packedWordWith packedPoint sliceTable 20 m = 0 := by
  cases m
  · exact word_20_u
  · exact word_20_v
  · exact word_20_w

private theorem word_21_u :
    packedWordWith packedPoint sliceTable 21 .u = 0 := by
  decide +kernel

private theorem word_21_v :
    packedWordWith packedPoint sliceTable 21 .v = 0 := by
  decide +kernel

private theorem word_21_w :
    packedWordWith packedPoint sliceTable 21 .w = 0 := by
  decide +kernel

theorem packedTerm21 (m : Mode) : packedWordWith packedPoint sliceTable 21 m = 0 := by
  cases m
  · exact word_21_u
  · exact word_21_v
  · exact word_21_w

private theorem word_22_u :
    packedWordWith packedPoint sliceTable 22 .u = 0 := by
  decide +kernel

private theorem word_22_v :
    packedWordWith packedPoint sliceTable 22 .v = 0 := by
  decide +kernel

private theorem word_22_w :
    packedWordWith packedPoint sliceTable 22 .w = 0 := by
  decide +kernel

theorem packedTerm22 (m : Mode) : packedWordWith packedPoint sliceTable 22 m = 0 := by
  cases m
  · exact word_22_u
  · exact word_22_v
  · exact word_22_w

private theorem word_23_u :
    packedWordWith packedPoint sliceTable 23 .u = 0 := by
  decide +kernel

private theorem word_23_v :
    packedWordWith packedPoint sliceTable 23 .v = 0 := by
  decide +kernel

private theorem word_23_w :
    packedWordWith packedPoint sliceTable 23 .w = 0 := by
  decide +kernel

theorem packedTerm23 (m : Mode) : packedWordWith packedPoint sliceTable 23 m = 0 := by
  cases m
  · exact word_23_u
  · exact word_23_v
  · exact word_23_w

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
