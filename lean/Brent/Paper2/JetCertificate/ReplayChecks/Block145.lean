import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4640,4672). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4640 : checkNode (4640 : NodeIndex) = true := by
  decide +kernel

private theorem node4641 : checkNode (4641 : NodeIndex) = true := by
  decide +kernel

private theorem node4642 : checkNode (4642 : NodeIndex) = true := by
  decide +kernel

private theorem node4643 : checkNode (4643 : NodeIndex) = true := by
  decide +kernel

private theorem node4644 : checkNode (4644 : NodeIndex) = true := by
  decide +kernel

private theorem node4645 : checkNode (4645 : NodeIndex) = true := by
  decide +kernel

private theorem node4646 : checkNode (4646 : NodeIndex) = true := by
  decide +kernel

private theorem node4647 : checkNode (4647 : NodeIndex) = true := by
  decide +kernel

private theorem node4648 : checkNode (4648 : NodeIndex) = true := by
  decide +kernel

private theorem node4649 : checkNode (4649 : NodeIndex) = true := by
  decide +kernel

private theorem node4650 : checkNode (4650 : NodeIndex) = true := by
  decide +kernel

private theorem node4651 : checkNode (4651 : NodeIndex) = true := by
  decide +kernel

private theorem node4652 : checkNode (4652 : NodeIndex) = true := by
  decide +kernel

private theorem node4653 : checkNode (4653 : NodeIndex) = true := by
  decide +kernel

private theorem node4654 : checkNode (4654 : NodeIndex) = true := by
  decide +kernel

private theorem node4655 : checkNode (4655 : NodeIndex) = true := by
  decide +kernel

private theorem node4656 : checkNode (4656 : NodeIndex) = true := by
  decide +kernel

private theorem node4657 : checkNode (4657 : NodeIndex) = true := by
  decide +kernel

private theorem node4658 : checkNode (4658 : NodeIndex) = true := by
  decide +kernel

private theorem node4659 : checkNode (4659 : NodeIndex) = true := by
  decide +kernel

private theorem node4660 : checkNode (4660 : NodeIndex) = true := by
  decide +kernel

private theorem node4661 : checkNode (4661 : NodeIndex) = true := by
  decide +kernel

private theorem node4662 : checkNode (4662 : NodeIndex) = true := by
  decide +kernel

private theorem node4663 : checkNode (4663 : NodeIndex) = true := by
  decide +kernel

private theorem node4664 : checkNode (4664 : NodeIndex) = true := by
  decide +kernel

private theorem node4665 : checkNode (4665 : NodeIndex) = true := by
  decide +kernel

private theorem node4666 : checkNode (4666 : NodeIndex) = true := by
  decide +kernel

private theorem node4667 : checkNode (4667 : NodeIndex) = true := by
  decide +kernel

private theorem node4668 : checkNode (4668 : NodeIndex) = true := by
  decide +kernel

private theorem node4669 : checkNode (4669 : NodeIndex) = true := by
  decide +kernel

private theorem node4670 : checkNode (4670 : NodeIndex) = true := by
  decide +kernel

private theorem node4671 : checkNode (4671 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock145 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4640 + i.val)) = true := by
  fin_cases i
  · exact node4640
  · exact node4641
  · exact node4642
  · exact node4643
  · exact node4644
  · exact node4645
  · exact node4646
  · exact node4647
  · exact node4648
  · exact node4649
  · exact node4650
  · exact node4651
  · exact node4652
  · exact node4653
  · exact node4654
  · exact node4655
  · exact node4656
  · exact node4657
  · exact node4658
  · exact node4659
  · exact node4660
  · exact node4661
  · exact node4662
  · exact node4663
  · exact node4664
  · exact node4665
  · exact node4666
  · exact node4667
  · exact node4668
  · exact node4669
  · exact node4670
  · exact node4671

end Brent.Paper2.JetCertificate
