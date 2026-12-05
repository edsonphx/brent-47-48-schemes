import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [704,736). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0704 : checkNode (704 : NodeIndex) = true := by
  decide +kernel

private theorem node0705 : checkNode (705 : NodeIndex) = true := by
  decide +kernel

private theorem node0706 : checkNode (706 : NodeIndex) = true := by
  decide +kernel

private theorem node0707 : checkNode (707 : NodeIndex) = true := by
  decide +kernel

private theorem node0708 : checkNode (708 : NodeIndex) = true := by
  decide +kernel

private theorem node0709 : checkNode (709 : NodeIndex) = true := by
  decide +kernel

private theorem node0710 : checkNode (710 : NodeIndex) = true := by
  decide +kernel

private theorem node0711 : checkNode (711 : NodeIndex) = true := by
  decide +kernel

private theorem node0712 : checkNode (712 : NodeIndex) = true := by
  decide +kernel

private theorem node0713 : checkNode (713 : NodeIndex) = true := by
  decide +kernel

private theorem node0714 : checkNode (714 : NodeIndex) = true := by
  decide +kernel

private theorem node0715 : checkNode (715 : NodeIndex) = true := by
  decide +kernel

private theorem node0716 : checkNode (716 : NodeIndex) = true := by
  decide +kernel

private theorem node0717 : checkNode (717 : NodeIndex) = true := by
  decide +kernel

private theorem node0718 : checkNode (718 : NodeIndex) = true := by
  decide +kernel

private theorem node0719 : checkNode (719 : NodeIndex) = true := by
  decide +kernel

private theorem node0720 : checkNode (720 : NodeIndex) = true := by
  decide +kernel

private theorem node0721 : checkNode (721 : NodeIndex) = true := by
  decide +kernel

private theorem node0722 : checkNode (722 : NodeIndex) = true := by
  decide +kernel

private theorem node0723 : checkNode (723 : NodeIndex) = true := by
  decide +kernel

private theorem node0724 : checkNode (724 : NodeIndex) = true := by
  decide +kernel

private theorem node0725 : checkNode (725 : NodeIndex) = true := by
  decide +kernel

private theorem node0726 : checkNode (726 : NodeIndex) = true := by
  decide +kernel

private theorem node0727 : checkNode (727 : NodeIndex) = true := by
  decide +kernel

private theorem node0728 : checkNode (728 : NodeIndex) = true := by
  decide +kernel

private theorem node0729 : checkNode (729 : NodeIndex) = true := by
  decide +kernel

private theorem node0730 : checkNode (730 : NodeIndex) = true := by
  decide +kernel

private theorem node0731 : checkNode (731 : NodeIndex) = true := by
  decide +kernel

private theorem node0732 : checkNode (732 : NodeIndex) = true := by
  decide +kernel

private theorem node0733 : checkNode (733 : NodeIndex) = true := by
  decide +kernel

private theorem node0734 : checkNode (734 : NodeIndex) = true := by
  decide +kernel

private theorem node0735 : checkNode (735 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock022 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (704 + i.val)) = true := by
  fin_cases i
  · exact node0704
  · exact node0705
  · exact node0706
  · exact node0707
  · exact node0708
  · exact node0709
  · exact node0710
  · exact node0711
  · exact node0712
  · exact node0713
  · exact node0714
  · exact node0715
  · exact node0716
  · exact node0717
  · exact node0718
  · exact node0719
  · exact node0720
  · exact node0721
  · exact node0722
  · exact node0723
  · exact node0724
  · exact node0725
  · exact node0726
  · exact node0727
  · exact node0728
  · exact node0729
  · exact node0730
  · exact node0731
  · exact node0732
  · exact node0733
  · exact node0734
  · exact node0735

end Brent.Paper2.JetCertificate
