import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedPart00
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedPart01
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedPart02
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedPart03
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedPart04
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B.PackedPart05

namespace Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
open Brent.PackedRank Brent.PackedRank.RightInverse Brent.Paper2.BinaryLift.Packed
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Transfer all 141 packed word decisions to the original 2256 scalar checks. -/
theorem packedChecked : ∀ i, dualCheck .gamma47B mask i = true := by
  apply dualCheck_of_all_words .gamma47B mask packedPoint sliceTable packedPoint_eq sliceTable_eq
  intro s m
  fin_cases s
  · exact packedTerm00 m
  · exact packedTerm01 m
  · exact packedTerm02 m
  · exact packedTerm03 m
  · exact packedTerm04 m
  · exact packedTerm05 m
  · exact packedTerm06 m
  · exact packedTerm07 m
  · exact packedTerm08 m
  · exact packedTerm09 m
  · exact packedTerm10 m
  · exact packedTerm11 m
  · exact packedTerm12 m
  · exact packedTerm13 m
  · exact packedTerm14 m
  · exact packedTerm15 m
  · exact packedTerm16 m
  · exact packedTerm17 m
  · exact packedTerm18 m
  · exact packedTerm19 m
  · exact packedTerm20 m
  · exact packedTerm21 m
  · exact packedTerm22 m
  · exact packedTerm23 m
  · exact packedTerm24 m
  · exact packedTerm25 m
  · exact packedTerm26 m
  · exact packedTerm27 m
  · exact packedTerm28 m
  · exact packedTerm29 m
  · exact packedTerm30 m
  · exact packedTerm31 m
  · exact packedTerm32 m
  · exact packedTerm33 m
  · exact packedTerm34 m
  · exact packedTerm35 m
  · exact packedTerm36 m
  · exact packedTerm37 m
  · exact packedTerm38 m
  · exact packedTerm39 m
  · exact packedTerm40 m
  · exact packedTerm41 m
  · exact packedTerm42 m
  · exact packedTerm43 m
  · exact packedTerm44 m
  · exact packedTerm45 m
  · exact packedTerm46 m

end Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
