import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedFactors
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedMask

namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem word_40_u :
    packedWordWith packedPoint sliceTable 40 .u = 0 := by
  decide +kernel

private theorem word_40_v :
    packedWordWith packedPoint sliceTable 40 .v = 0 := by
  decide +kernel

private theorem word_40_w :
    packedWordWith packedPoint sliceTable 40 .w = 0 := by
  decide +kernel

theorem packedTerm40 (m : Mode) : packedWordWith packedPoint sliceTable 40 m = 0 := by
  cases m
  · exact word_40_u
  · exact word_40_v
  · exact word_40_w

private theorem word_41_u :
    packedWordWith packedPoint sliceTable 41 .u = 0 := by
  decide +kernel

private theorem word_41_v :
    packedWordWith packedPoint sliceTable 41 .v = 0 := by
  decide +kernel

private theorem word_41_w :
    packedWordWith packedPoint sliceTable 41 .w = 0 := by
  decide +kernel

theorem packedTerm41 (m : Mode) : packedWordWith packedPoint sliceTable 41 m = 0 := by
  cases m
  · exact word_41_u
  · exact word_41_v
  · exact word_41_w

private theorem word_42_u :
    packedWordWith packedPoint sliceTable 42 .u = 0 := by
  decide +kernel

private theorem word_42_v :
    packedWordWith packedPoint sliceTable 42 .v = 0 := by
  decide +kernel

private theorem word_42_w :
    packedWordWith packedPoint sliceTable 42 .w = 0 := by
  decide +kernel

theorem packedTerm42 (m : Mode) : packedWordWith packedPoint sliceTable 42 m = 0 := by
  cases m
  · exact word_42_u
  · exact word_42_v
  · exact word_42_w

private theorem word_43_u :
    packedWordWith packedPoint sliceTable 43 .u = 0 := by
  decide +kernel

private theorem word_43_v :
    packedWordWith packedPoint sliceTable 43 .v = 0 := by
  decide +kernel

private theorem word_43_w :
    packedWordWith packedPoint sliceTable 43 .w = 0 := by
  decide +kernel

theorem packedTerm43 (m : Mode) : packedWordWith packedPoint sliceTable 43 m = 0 := by
  cases m
  · exact word_43_u
  · exact word_43_v
  · exact word_43_w

private theorem word_44_u :
    packedWordWith packedPoint sliceTable 44 .u = 0 := by
  decide +kernel

private theorem word_44_v :
    packedWordWith packedPoint sliceTable 44 .v = 0 := by
  decide +kernel

private theorem word_44_w :
    packedWordWith packedPoint sliceTable 44 .w = 0 := by
  decide +kernel

theorem packedTerm44 (m : Mode) : packedWordWith packedPoint sliceTable 44 m = 0 := by
  cases m
  · exact word_44_u
  · exact word_44_v
  · exact word_44_w

private theorem word_45_u :
    packedWordWith packedPoint sliceTable 45 .u = 0 := by
  decide +kernel

private theorem word_45_v :
    packedWordWith packedPoint sliceTable 45 .v = 0 := by
  decide +kernel

private theorem word_45_w :
    packedWordWith packedPoint sliceTable 45 .w = 0 := by
  decide +kernel

theorem packedTerm45 (m : Mode) : packedWordWith packedPoint sliceTable 45 m = 0 := by
  cases m
  · exact word_45_u
  · exact word_45_v
  · exact word_45_w

private theorem word_46_u :
    packedWordWith packedPoint sliceTable 46 .u = 0 := by
  decide +kernel

private theorem word_46_v :
    packedWordWith packedPoint sliceTable 46 .v = 0 := by
  decide +kernel

private theorem word_46_w :
    packedWordWith packedPoint sliceTable 46 .w = 0 := by
  decide +kernel

theorem packedTerm46 (m : Mode) : packedWordWith packedPoint sliceTable 46 m = 0 := by
  cases m
  · exact word_46_u
  · exact word_46_v
  · exact word_46_w

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
