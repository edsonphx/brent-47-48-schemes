import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4704,4736). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4704 : checkNode (4704 : NodeIndex) = true := by
  decide +kernel

private theorem node4705 : checkNode (4705 : NodeIndex) = true := by
  decide +kernel

private theorem node4706 : checkNode (4706 : NodeIndex) = true := by
  decide +kernel

private theorem node4707 : checkNode (4707 : NodeIndex) = true := by
  decide +kernel

private theorem node4708 : checkNode (4708 : NodeIndex) = true := by
  decide +kernel

private theorem node4709 : checkNode (4709 : NodeIndex) = true := by
  decide +kernel

private theorem node4710 : checkNode (4710 : NodeIndex) = true := by
  decide +kernel

private theorem node4711 : checkNode (4711 : NodeIndex) = true := by
  decide +kernel

private theorem node4712 : checkNode (4712 : NodeIndex) = true := by
  decide +kernel

private theorem node4713 : checkNode (4713 : NodeIndex) = true := by
  decide +kernel

private theorem node4714 : checkNode (4714 : NodeIndex) = true := by
  decide +kernel

private theorem node4715 : checkNode (4715 : NodeIndex) = true := by
  decide +kernel

private theorem node4716 : checkNode (4716 : NodeIndex) = true := by
  decide +kernel

private theorem node4717 : checkNode (4717 : NodeIndex) = true := by
  decide +kernel

private theorem node4718 : checkNode (4718 : NodeIndex) = true := by
  decide +kernel

private theorem node4719 : checkNode (4719 : NodeIndex) = true := by
  decide +kernel

private theorem node4720 : checkNode (4720 : NodeIndex) = true := by
  decide +kernel

private theorem node4721 : checkNode (4721 : NodeIndex) = true := by
  decide +kernel

private theorem node4722 : checkNode (4722 : NodeIndex) = true := by
  decide +kernel

private theorem node4723 : checkNode (4723 : NodeIndex) = true := by
  decide +kernel

private theorem node4724 : checkNode (4724 : NodeIndex) = true := by
  decide +kernel

private theorem node4725 : checkNode (4725 : NodeIndex) = true := by
  decide +kernel

private theorem node4726 : checkNode (4726 : NodeIndex) = true := by
  decide +kernel

private theorem node4727 : checkNode (4727 : NodeIndex) = true := by
  decide +kernel

private theorem node4728 : checkNode (4728 : NodeIndex) = true := by
  decide +kernel

private theorem node4729 : checkNode (4729 : NodeIndex) = true := by
  decide +kernel

private theorem node4730 : checkNode (4730 : NodeIndex) = true := by
  decide +kernel

private theorem node4731 : checkNode (4731 : NodeIndex) = true := by
  decide +kernel

private theorem node4732 : checkNode (4732 : NodeIndex) = true := by
  decide +kernel

private theorem node4733 : checkNode (4733 : NodeIndex) = true := by
  decide +kernel

private theorem node4734 : checkNode (4734 : NodeIndex) = true := by
  decide +kernel

private theorem node4735 : checkNode (4735 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock147 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4704 + i.val)) = true := by
  fin_cases i
  · exact node4704
  · exact node4705
  · exact node4706
  · exact node4707
  · exact node4708
  · exact node4709
  · exact node4710
  · exact node4711
  · exact node4712
  · exact node4713
  · exact node4714
  · exact node4715
  · exact node4716
  · exact node4717
  · exact node4718
  · exact node4719
  · exact node4720
  · exact node4721
  · exact node4722
  · exact node4723
  · exact node4724
  · exact node4725
  · exact node4726
  · exact node4727
  · exact node4728
  · exact node4729
  · exact node4730
  · exact node4731
  · exact node4732
  · exact node4733
  · exact node4734
  · exact node4735

end Brent.Paper2.JetCertificate
