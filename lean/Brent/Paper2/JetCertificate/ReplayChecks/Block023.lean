import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [736,768). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0736 : checkNode (736 : NodeIndex) = true := by
  decide +kernel

private theorem node0737 : checkNode (737 : NodeIndex) = true := by
  decide +kernel

private theorem node0738 : checkNode (738 : NodeIndex) = true := by
  decide +kernel

private theorem node0739 : checkNode (739 : NodeIndex) = true := by
  decide +kernel

private theorem node0740 : checkNode (740 : NodeIndex) = true := by
  decide +kernel

private theorem node0741 : checkNode (741 : NodeIndex) = true := by
  decide +kernel

private theorem node0742 : checkNode (742 : NodeIndex) = true := by
  decide +kernel

private theorem node0743 : checkNode (743 : NodeIndex) = true := by
  decide +kernel

private theorem node0744 : checkNode (744 : NodeIndex) = true := by
  decide +kernel

private theorem node0745 : checkNode (745 : NodeIndex) = true := by
  decide +kernel

private theorem node0746 : checkNode (746 : NodeIndex) = true := by
  decide +kernel

private theorem node0747 : checkNode (747 : NodeIndex) = true := by
  decide +kernel

private theorem node0748 : checkNode (748 : NodeIndex) = true := by
  decide +kernel

private theorem node0749 : checkNode (749 : NodeIndex) = true := by
  decide +kernel

private theorem node0750 : checkNode (750 : NodeIndex) = true := by
  decide +kernel

private theorem node0751 : checkNode (751 : NodeIndex) = true := by
  decide +kernel

private theorem node0752 : checkNode (752 : NodeIndex) = true := by
  decide +kernel

private theorem node0753 : checkNode (753 : NodeIndex) = true := by
  decide +kernel

private theorem node0754 : checkNode (754 : NodeIndex) = true := by
  decide +kernel

private theorem node0755 : checkNode (755 : NodeIndex) = true := by
  decide +kernel

private theorem node0756 : checkNode (756 : NodeIndex) = true := by
  decide +kernel

private theorem node0757 : checkNode (757 : NodeIndex) = true := by
  decide +kernel

private theorem node0758 : checkNode (758 : NodeIndex) = true := by
  decide +kernel

private theorem node0759 : checkNode (759 : NodeIndex) = true := by
  decide +kernel

private theorem node0760 : checkNode (760 : NodeIndex) = true := by
  decide +kernel

private theorem node0761 : checkNode (761 : NodeIndex) = true := by
  decide +kernel

private theorem node0762 : checkNode (762 : NodeIndex) = true := by
  decide +kernel

private theorem node0763 : checkNode (763 : NodeIndex) = true := by
  decide +kernel

private theorem node0764 : checkNode (764 : NodeIndex) = true := by
  decide +kernel

private theorem node0765 : checkNode (765 : NodeIndex) = true := by
  decide +kernel

private theorem node0766 : checkNode (766 : NodeIndex) = true := by
  decide +kernel

private theorem node0767 : checkNode (767 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock023 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (736 + i.val)) = true := by
  fin_cases i
  · exact node0736
  · exact node0737
  · exact node0738
  · exact node0739
  · exact node0740
  · exact node0741
  · exact node0742
  · exact node0743
  · exact node0744
  · exact node0745
  · exact node0746
  · exact node0747
  · exact node0748
  · exact node0749
  · exact node0750
  · exact node0751
  · exact node0752
  · exact node0753
  · exact node0754
  · exact node0755
  · exact node0756
  · exact node0757
  · exact node0758
  · exact node0759
  · exact node0760
  · exact node0761
  · exact node0762
  · exact node0763
  · exact node0764
  · exact node0765
  · exact node0766
  · exact node0767

end Brent.Paper2.JetCertificate
