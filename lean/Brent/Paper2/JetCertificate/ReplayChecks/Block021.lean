import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [672,704). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0672 : checkNode (672 : NodeIndex) = true := by
  decide +kernel

private theorem node0673 : checkNode (673 : NodeIndex) = true := by
  decide +kernel

private theorem node0674 : checkNode (674 : NodeIndex) = true := by
  decide +kernel

private theorem node0675 : checkNode (675 : NodeIndex) = true := by
  decide +kernel

private theorem node0676 : checkNode (676 : NodeIndex) = true := by
  decide +kernel

private theorem node0677 : checkNode (677 : NodeIndex) = true := by
  decide +kernel

private theorem node0678 : checkNode (678 : NodeIndex) = true := by
  decide +kernel

private theorem node0679 : checkNode (679 : NodeIndex) = true := by
  decide +kernel

private theorem node0680 : checkNode (680 : NodeIndex) = true := by
  decide +kernel

private theorem node0681 : checkNode (681 : NodeIndex) = true := by
  decide +kernel

private theorem node0682 : checkNode (682 : NodeIndex) = true := by
  decide +kernel

private theorem node0683 : checkNode (683 : NodeIndex) = true := by
  decide +kernel

private theorem node0684 : checkNode (684 : NodeIndex) = true := by
  decide +kernel

private theorem node0685 : checkNode (685 : NodeIndex) = true := by
  decide +kernel

private theorem node0686 : checkNode (686 : NodeIndex) = true := by
  decide +kernel

private theorem node0687 : checkNode (687 : NodeIndex) = true := by
  decide +kernel

private theorem node0688 : checkNode (688 : NodeIndex) = true := by
  decide +kernel

private theorem node0689 : checkNode (689 : NodeIndex) = true := by
  decide +kernel

private theorem node0690 : checkNode (690 : NodeIndex) = true := by
  decide +kernel

private theorem node0691 : checkNode (691 : NodeIndex) = true := by
  decide +kernel

private theorem node0692 : checkNode (692 : NodeIndex) = true := by
  decide +kernel

private theorem node0693 : checkNode (693 : NodeIndex) = true := by
  decide +kernel

private theorem node0694 : checkNode (694 : NodeIndex) = true := by
  decide +kernel

private theorem node0695 : checkNode (695 : NodeIndex) = true := by
  decide +kernel

private theorem node0696 : checkNode (696 : NodeIndex) = true := by
  decide +kernel

private theorem node0697 : checkNode (697 : NodeIndex) = true := by
  decide +kernel

private theorem node0698 : checkNode (698 : NodeIndex) = true := by
  decide +kernel

private theorem node0699 : checkNode (699 : NodeIndex) = true := by
  decide +kernel

private theorem node0700 : checkNode (700 : NodeIndex) = true := by
  decide +kernel

private theorem node0701 : checkNode (701 : NodeIndex) = true := by
  decide +kernel

private theorem node0702 : checkNode (702 : NodeIndex) = true := by
  decide +kernel

private theorem node0703 : checkNode (703 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock021 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (672 + i.val)) = true := by
  fin_cases i
  · exact node0672
  · exact node0673
  · exact node0674
  · exact node0675
  · exact node0676
  · exact node0677
  · exact node0678
  · exact node0679
  · exact node0680
  · exact node0681
  · exact node0682
  · exact node0683
  · exact node0684
  · exact node0685
  · exact node0686
  · exact node0687
  · exact node0688
  · exact node0689
  · exact node0690
  · exact node0691
  · exact node0692
  · exact node0693
  · exact node0694
  · exact node0695
  · exact node0696
  · exact node0697
  · exact node0698
  · exact node0699
  · exact node0700
  · exact node0701
  · exact node0702
  · exact node0703

end Brent.Paper2.JetCertificate
