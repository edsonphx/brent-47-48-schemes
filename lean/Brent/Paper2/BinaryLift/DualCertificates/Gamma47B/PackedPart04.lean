import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedFactors
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedMask

namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem word_32_u :
    packedWordWith packedPoint sliceTable 32 .u = 0 := by
  decide +kernel

private theorem word_32_v :
    packedWordWith packedPoint sliceTable 32 .v = 0 := by
  decide +kernel

private theorem word_32_w :
    packedWordWith packedPoint sliceTable 32 .w = 0 := by
  decide +kernel

theorem packedTerm32 (m : Mode) : packedWordWith packedPoint sliceTable 32 m = 0 := by
  cases m
  · exact word_32_u
  · exact word_32_v
  · exact word_32_w

private theorem word_33_u :
    packedWordWith packedPoint sliceTable 33 .u = 0 := by
  decide +kernel

private theorem word_33_v :
    packedWordWith packedPoint sliceTable 33 .v = 0 := by
  decide +kernel

private theorem word_33_w :
    packedWordWith packedPoint sliceTable 33 .w = 0 := by
  decide +kernel

theorem packedTerm33 (m : Mode) : packedWordWith packedPoint sliceTable 33 m = 0 := by
  cases m
  · exact word_33_u
  · exact word_33_v
  · exact word_33_w

private theorem word_34_u :
    packedWordWith packedPoint sliceTable 34 .u = 0 := by
  decide +kernel

private theorem word_34_v :
    packedWordWith packedPoint sliceTable 34 .v = 0 := by
  decide +kernel

private theorem word_34_w :
    packedWordWith packedPoint sliceTable 34 .w = 0 := by
  decide +kernel

theorem packedTerm34 (m : Mode) : packedWordWith packedPoint sliceTable 34 m = 0 := by
  cases m
  · exact word_34_u
  · exact word_34_v
  · exact word_34_w

private theorem word_35_u :
    packedWordWith packedPoint sliceTable 35 .u = 0 := by
  decide +kernel

private theorem word_35_v :
    packedWordWith packedPoint sliceTable 35 .v = 0 := by
  decide +kernel

private theorem word_35_w :
    packedWordWith packedPoint sliceTable 35 .w = 0 := by
  decide +kernel

theorem packedTerm35 (m : Mode) : packedWordWith packedPoint sliceTable 35 m = 0 := by
  cases m
  · exact word_35_u
  · exact word_35_v
  · exact word_35_w

private theorem word_36_u :
    packedWordWith packedPoint sliceTable 36 .u = 0 := by
  decide +kernel

private theorem word_36_v :
    packedWordWith packedPoint sliceTable 36 .v = 0 := by
  decide +kernel

private theorem word_36_w :
    packedWordWith packedPoint sliceTable 36 .w = 0 := by
  decide +kernel

theorem packedTerm36 (m : Mode) : packedWordWith packedPoint sliceTable 36 m = 0 := by
  cases m
  · exact word_36_u
  · exact word_36_v
  · exact word_36_w

private theorem word_37_u :
    packedWordWith packedPoint sliceTable 37 .u = 0 := by
  decide +kernel

private theorem word_37_v :
    packedWordWith packedPoint sliceTable 37 .v = 0 := by
  decide +kernel

private theorem word_37_w :
    packedWordWith packedPoint sliceTable 37 .w = 0 := by
  decide +kernel

theorem packedTerm37 (m : Mode) : packedWordWith packedPoint sliceTable 37 m = 0 := by
  cases m
  · exact word_37_u
  · exact word_37_v
  · exact word_37_w

private theorem word_38_u :
    packedWordWith packedPoint sliceTable 38 .u = 0 := by
  decide +kernel

private theorem word_38_v :
    packedWordWith packedPoint sliceTable 38 .v = 0 := by
  decide +kernel

private theorem word_38_w :
    packedWordWith packedPoint sliceTable 38 .w = 0 := by
  decide +kernel

theorem packedTerm38 (m : Mode) : packedWordWith packedPoint sliceTable 38 m = 0 := by
  cases m
  · exact word_38_u
  · exact word_38_v
  · exact word_38_w

private theorem word_39_u :
    packedWordWith packedPoint sliceTable 39 .u = 0 := by
  decide +kernel

private theorem word_39_v :
    packedWordWith packedPoint sliceTable 39 .v = 0 := by
  decide +kernel

private theorem word_39_w :
    packedWordWith packedPoint sliceTable 39 .w = 0 := by
  decide +kernel

theorem packedTerm39 (m : Mode) : packedWordWith packedPoint sliceTable 39 m = 0 := by
  cases m
  · exact word_39_u
  · exact word_39_v
  · exact word_39_w

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
