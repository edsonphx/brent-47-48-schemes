import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedFactors
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedMask

namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem word_08_u :
    packedWordWith packedPoint sliceTable 8 .u = 0 := by
  decide +kernel

private theorem word_08_v :
    packedWordWith packedPoint sliceTable 8 .v = 0 := by
  decide +kernel

private theorem word_08_w :
    packedWordWith packedPoint sliceTable 8 .w = 0 := by
  decide +kernel

theorem packedTerm08 (m : Mode) : packedWordWith packedPoint sliceTable 8 m = 0 := by
  cases m
  · exact word_08_u
  · exact word_08_v
  · exact word_08_w

private theorem word_09_u :
    packedWordWith packedPoint sliceTable 9 .u = 0 := by
  decide +kernel

private theorem word_09_v :
    packedWordWith packedPoint sliceTable 9 .v = 0 := by
  decide +kernel

private theorem word_09_w :
    packedWordWith packedPoint sliceTable 9 .w = 0 := by
  decide +kernel

theorem packedTerm09 (m : Mode) : packedWordWith packedPoint sliceTable 9 m = 0 := by
  cases m
  · exact word_09_u
  · exact word_09_v
  · exact word_09_w

private theorem word_10_u :
    packedWordWith packedPoint sliceTable 10 .u = 0 := by
  decide +kernel

private theorem word_10_v :
    packedWordWith packedPoint sliceTable 10 .v = 0 := by
  decide +kernel

private theorem word_10_w :
    packedWordWith packedPoint sliceTable 10 .w = 0 := by
  decide +kernel

theorem packedTerm10 (m : Mode) : packedWordWith packedPoint sliceTable 10 m = 0 := by
  cases m
  · exact word_10_u
  · exact word_10_v
  · exact word_10_w

private theorem word_11_u :
    packedWordWith packedPoint sliceTable 11 .u = 0 := by
  decide +kernel

private theorem word_11_v :
    packedWordWith packedPoint sliceTable 11 .v = 0 := by
  decide +kernel

private theorem word_11_w :
    packedWordWith packedPoint sliceTable 11 .w = 0 := by
  decide +kernel

theorem packedTerm11 (m : Mode) : packedWordWith packedPoint sliceTable 11 m = 0 := by
  cases m
  · exact word_11_u
  · exact word_11_v
  · exact word_11_w

private theorem word_12_u :
    packedWordWith packedPoint sliceTable 12 .u = 0 := by
  decide +kernel

private theorem word_12_v :
    packedWordWith packedPoint sliceTable 12 .v = 0 := by
  decide +kernel

private theorem word_12_w :
    packedWordWith packedPoint sliceTable 12 .w = 0 := by
  decide +kernel

theorem packedTerm12 (m : Mode) : packedWordWith packedPoint sliceTable 12 m = 0 := by
  cases m
  · exact word_12_u
  · exact word_12_v
  · exact word_12_w

private theorem word_13_u :
    packedWordWith packedPoint sliceTable 13 .u = 0 := by
  decide +kernel

private theorem word_13_v :
    packedWordWith packedPoint sliceTable 13 .v = 0 := by
  decide +kernel

private theorem word_13_w :
    packedWordWith packedPoint sliceTable 13 .w = 0 := by
  decide +kernel

theorem packedTerm13 (m : Mode) : packedWordWith packedPoint sliceTable 13 m = 0 := by
  cases m
  · exact word_13_u
  · exact word_13_v
  · exact word_13_w

private theorem word_14_u :
    packedWordWith packedPoint sliceTable 14 .u = 0 := by
  decide +kernel

private theorem word_14_v :
    packedWordWith packedPoint sliceTable 14 .v = 0 := by
  decide +kernel

private theorem word_14_w :
    packedWordWith packedPoint sliceTable 14 .w = 0 := by
  decide +kernel

theorem packedTerm14 (m : Mode) : packedWordWith packedPoint sliceTable 14 m = 0 := by
  cases m
  · exact word_14_u
  · exact word_14_v
  · exact word_14_w

private theorem word_15_u :
    packedWordWith packedPoint sliceTable 15 .u = 0 := by
  decide +kernel

private theorem word_15_v :
    packedWordWith packedPoint sliceTable 15 .v = 0 := by
  decide +kernel

private theorem word_15_w :
    packedWordWith packedPoint sliceTable 15 .w = 0 := by
  decide +kernel

theorem packedTerm15 (m : Mode) : packedWordWith packedPoint sliceTable 15 m = 0 := by
  cases m
  · exact word_15_u
  · exact word_15_v
  · exact word_15_w

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
