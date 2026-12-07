import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [640,672). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0640 : checkNode (640 : NodeIndex) = true := by
  decide +kernel

private theorem node0641 : checkNode (641 : NodeIndex) = true := by
  decide +kernel

private theorem node0642 : checkNode (642 : NodeIndex) = true := by
  decide +kernel

private theorem node0643 : checkNode (643 : NodeIndex) = true := by
  decide +kernel

private theorem node0644 : checkNode (644 : NodeIndex) = true := by
  decide +kernel

private theorem node0645 : checkNode (645 : NodeIndex) = true := by
  decide +kernel

private theorem node0646 : checkNode (646 : NodeIndex) = true := by
  decide +kernel

private theorem node0647 : checkNode (647 : NodeIndex) = true := by
  decide +kernel

private theorem node0648 : checkNode (648 : NodeIndex) = true := by
  decide +kernel

private theorem node0649 : checkNode (649 : NodeIndex) = true := by
  decide +kernel

private theorem node0650 : checkNode (650 : NodeIndex) = true := by
  decide +kernel

private theorem node0651 : checkNode (651 : NodeIndex) = true := by
  decide +kernel

private theorem node0652 : checkNode (652 : NodeIndex) = true := by
  decide +kernel

private theorem node0653 : checkNode (653 : NodeIndex) = true := by
  decide +kernel

private theorem node0654 : checkNode (654 : NodeIndex) = true := by
  decide +kernel

private theorem node0655 : checkNode (655 : NodeIndex) = true := by
  decide +kernel

private theorem node0656 : checkNode (656 : NodeIndex) = true := by
  decide +kernel

private theorem node0657 : checkNode (657 : NodeIndex) = true := by
  decide +kernel

private theorem node0658 : checkNode (658 : NodeIndex) = true := by
  decide +kernel

private theorem node0659 : checkNode (659 : NodeIndex) = true := by
  decide +kernel

private theorem node0660 : checkNode (660 : NodeIndex) = true := by
  decide +kernel

private theorem node0661 : checkNode (661 : NodeIndex) = true := by
  decide +kernel

private theorem node0662 : checkNode (662 : NodeIndex) = true := by
  decide +kernel

private theorem node0663 : checkNode (663 : NodeIndex) = true := by
  decide +kernel

private theorem node0664 : checkNode (664 : NodeIndex) = true := by
  decide +kernel

private theorem node0665 : checkNode (665 : NodeIndex) = true := by
  decide +kernel

private theorem node0666 : checkNode (666 : NodeIndex) = true := by
  decide +kernel

private theorem node0667 : checkNode (667 : NodeIndex) = true := by
  decide +kernel

private theorem node0668 : checkNode (668 : NodeIndex) = true := by
  decide +kernel

private theorem node0669 : checkNode (669 : NodeIndex) = true := by
  decide +kernel

private theorem node0670 : checkNode (670 : NodeIndex) = true := by
  decide +kernel

private theorem node0671 : checkNode (671 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock020 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (640 + i.val)) = true := by
  fin_cases i
  · exact node0640
  · exact node0641
  · exact node0642
  · exact node0643
  · exact node0644
  · exact node0645
  · exact node0646
  · exact node0647
  · exact node0648
  · exact node0649
  · exact node0650
  · exact node0651
  · exact node0652
  · exact node0653
  · exact node0654
  · exact node0655
  · exact node0656
  · exact node0657
  · exact node0658
  · exact node0659
  · exact node0660
  · exact node0661
  · exact node0662
  · exact node0663
  · exact node0664
  · exact node0665
  · exact node0666
  · exact node0667
  · exact node0668
  · exact node0669
  · exact node0670
  · exact node0671

end Brent.Paper2.JetCertificate
