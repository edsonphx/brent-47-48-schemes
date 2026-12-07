import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedFactors
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedMask

namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem word_24_u :
    packedWordWith packedPoint sliceTable 24 .u = 0 := by
  decide +kernel

private theorem word_24_v :
    packedWordWith packedPoint sliceTable 24 .v = 0 := by
  decide +kernel

private theorem word_24_w :
    packedWordWith packedPoint sliceTable 24 .w = 0 := by
  decide +kernel

theorem packedTerm24 (m : Mode) : packedWordWith packedPoint sliceTable 24 m = 0 := by
  cases m
  · exact word_24_u
  · exact word_24_v
  · exact word_24_w

private theorem word_25_u :
    packedWordWith packedPoint sliceTable 25 .u = 0 := by
  decide +kernel

private theorem word_25_v :
    packedWordWith packedPoint sliceTable 25 .v = 0 := by
  decide +kernel

private theorem word_25_w :
    packedWordWith packedPoint sliceTable 25 .w = 0 := by
  decide +kernel

theorem packedTerm25 (m : Mode) : packedWordWith packedPoint sliceTable 25 m = 0 := by
  cases m
  · exact word_25_u
  · exact word_25_v
  · exact word_25_w

private theorem word_26_u :
    packedWordWith packedPoint sliceTable 26 .u = 0 := by
  decide +kernel

private theorem word_26_v :
    packedWordWith packedPoint sliceTable 26 .v = 0 := by
  decide +kernel

private theorem word_26_w :
    packedWordWith packedPoint sliceTable 26 .w = 0 := by
  decide +kernel

theorem packedTerm26 (m : Mode) : packedWordWith packedPoint sliceTable 26 m = 0 := by
  cases m
  · exact word_26_u
  · exact word_26_v
  · exact word_26_w

private theorem word_27_u :
    packedWordWith packedPoint sliceTable 27 .u = 0 := by
  decide +kernel

private theorem word_27_v :
    packedWordWith packedPoint sliceTable 27 .v = 0 := by
  decide +kernel

private theorem word_27_w :
    packedWordWith packedPoint sliceTable 27 .w = 0 := by
  decide +kernel

theorem packedTerm27 (m : Mode) : packedWordWith packedPoint sliceTable 27 m = 0 := by
  cases m
  · exact word_27_u
  · exact word_27_v
  · exact word_27_w

private theorem word_28_u :
    packedWordWith packedPoint sliceTable 28 .u = 0 := by
  decide +kernel

private theorem word_28_v :
    packedWordWith packedPoint sliceTable 28 .v = 0 := by
  decide +kernel

private theorem word_28_w :
    packedWordWith packedPoint sliceTable 28 .w = 0 := by
  decide +kernel

theorem packedTerm28 (m : Mode) : packedWordWith packedPoint sliceTable 28 m = 0 := by
  cases m
  · exact word_28_u
  · exact word_28_v
  · exact word_28_w

private theorem word_29_u :
    packedWordWith packedPoint sliceTable 29 .u = 0 := by
  decide +kernel

private theorem word_29_v :
    packedWordWith packedPoint sliceTable 29 .v = 0 := by
  decide +kernel

private theorem word_29_w :
    packedWordWith packedPoint sliceTable 29 .w = 0 := by
  decide +kernel

theorem packedTerm29 (m : Mode) : packedWordWith packedPoint sliceTable 29 m = 0 := by
  cases m
  · exact word_29_u
  · exact word_29_v
  · exact word_29_w

private theorem word_30_u :
    packedWordWith packedPoint sliceTable 30 .u = 0 := by
  decide +kernel

private theorem word_30_v :
    packedWordWith packedPoint sliceTable 30 .v = 0 := by
  decide +kernel

private theorem word_30_w :
    packedWordWith packedPoint sliceTable 30 .w = 0 := by
  decide +kernel

theorem packedTerm30 (m : Mode) : packedWordWith packedPoint sliceTable 30 m = 0 := by
  cases m
  · exact word_30_u
  · exact word_30_v
  · exact word_30_w

private theorem word_31_u :
    packedWordWith packedPoint sliceTable 31 .u = 0 := by
  decide +kernel

private theorem word_31_v :
    packedWordWith packedPoint sliceTable 31 .v = 0 := by
  decide +kernel

private theorem word_31_w :
    packedWordWith packedPoint sliceTable 31 .w = 0 := by
  decide +kernel

theorem packedTerm31 (m : Mode) : packedWordWith packedPoint sliceTable 31 m = 0 := by
  cases m
  · exact word_31_u
  · exact word_31_v
  · exact word_31_w

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
