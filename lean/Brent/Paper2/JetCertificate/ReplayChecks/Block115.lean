import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3680,3712). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3680 : checkNode (3680 : NodeIndex) = true := by
  decide +kernel

private theorem node3681 : checkNode (3681 : NodeIndex) = true := by
  decide +kernel

private theorem node3682 : checkNode (3682 : NodeIndex) = true := by
  decide +kernel

private theorem node3683 : checkNode (3683 : NodeIndex) = true := by
  decide +kernel

private theorem node3684 : checkNode (3684 : NodeIndex) = true := by
  decide +kernel

private theorem node3685 : checkNode (3685 : NodeIndex) = true := by
  decide +kernel

private theorem node3686 : checkNode (3686 : NodeIndex) = true := by
  decide +kernel

private theorem node3687 : checkNode (3687 : NodeIndex) = true := by
  decide +kernel

private theorem node3688 : checkNode (3688 : NodeIndex) = true := by
  decide +kernel

private theorem node3689 : checkNode (3689 : NodeIndex) = true := by
  decide +kernel

private theorem node3690 : checkNode (3690 : NodeIndex) = true := by
  decide +kernel

private theorem node3691 : checkNode (3691 : NodeIndex) = true := by
  decide +kernel

private theorem node3692 : checkNode (3692 : NodeIndex) = true := by
  decide +kernel

private theorem node3693 : checkNode (3693 : NodeIndex) = true := by
  decide +kernel

private theorem node3694 : checkNode (3694 : NodeIndex) = true := by
  decide +kernel

private theorem node3695 : checkNode (3695 : NodeIndex) = true := by
  decide +kernel

private theorem node3696 : checkNode (3696 : NodeIndex) = true := by
  decide +kernel

private theorem node3697 : checkNode (3697 : NodeIndex) = true := by
  decide +kernel

private theorem node3698 : checkNode (3698 : NodeIndex) = true := by
  decide +kernel

private theorem node3699 : checkNode (3699 : NodeIndex) = true := by
  decide +kernel

private theorem node3700 : checkNode (3700 : NodeIndex) = true := by
  decide +kernel

private theorem node3701 : checkNode (3701 : NodeIndex) = true := by
  decide +kernel

private theorem node3702 : checkNode (3702 : NodeIndex) = true := by
  decide +kernel

private theorem node3703 : checkNode (3703 : NodeIndex) = true := by
  decide +kernel

private theorem node3704 : checkNode (3704 : NodeIndex) = true := by
  decide +kernel

private theorem node3705 : checkNode (3705 : NodeIndex) = true := by
  decide +kernel

private theorem node3706 : checkNode (3706 : NodeIndex) = true := by
  decide +kernel

private theorem node3707 : checkNode (3707 : NodeIndex) = true := by
  decide +kernel

private theorem node3708 : checkNode (3708 : NodeIndex) = true := by
  decide +kernel

private theorem node3709 : checkNode (3709 : NodeIndex) = true := by
  decide +kernel

private theorem node3710 : checkNode (3710 : NodeIndex) = true := by
  decide +kernel

private theorem node3711 : checkNode (3711 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock115 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3680 + i.val)) = true := by
  fin_cases i
  · exact node3680
  · exact node3681
  · exact node3682
  · exact node3683
  · exact node3684
  · exact node3685
  · exact node3686
  · exact node3687
  · exact node3688
  · exact node3689
  · exact node3690
  · exact node3691
  · exact node3692
  · exact node3693
  · exact node3694
  · exact node3695
  · exact node3696
  · exact node3697
  · exact node3698
  · exact node3699
  · exact node3700
  · exact node3701
  · exact node3702
  · exact node3703
  · exact node3704
  · exact node3705
  · exact node3706
  · exact node3707
  · exact node3708
  · exact node3709
  · exact node3710
  · exact node3711

end Brent.Paper2.JetCertificate
