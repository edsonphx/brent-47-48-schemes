import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [3616,3648). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node3616 : checkNode (3616 : NodeIndex) = true := by
  decide +kernel

private theorem node3617 : checkNode (3617 : NodeIndex) = true := by
  decide +kernel

private theorem node3618 : checkNode (3618 : NodeIndex) = true := by
  decide +kernel

private theorem node3619 : checkNode (3619 : NodeIndex) = true := by
  decide +kernel

private theorem node3620 : checkNode (3620 : NodeIndex) = true := by
  decide +kernel

private theorem node3621 : checkNode (3621 : NodeIndex) = true := by
  decide +kernel

private theorem node3622 : checkNode (3622 : NodeIndex) = true := by
  decide +kernel

private theorem node3623 : checkNode (3623 : NodeIndex) = true := by
  decide +kernel

private theorem node3624 : checkNode (3624 : NodeIndex) = true := by
  decide +kernel

private theorem node3625 : checkNode (3625 : NodeIndex) = true := by
  decide +kernel

private theorem node3626 : checkNode (3626 : NodeIndex) = true := by
  decide +kernel

private theorem node3627 : checkNode (3627 : NodeIndex) = true := by
  decide +kernel

private theorem node3628 : checkNode (3628 : NodeIndex) = true := by
  decide +kernel

private theorem node3629 : checkNode (3629 : NodeIndex) = true := by
  decide +kernel

private theorem node3630 : checkNode (3630 : NodeIndex) = true := by
  decide +kernel

private theorem node3631 : checkNode (3631 : NodeIndex) = true := by
  decide +kernel

private theorem node3632 : checkNode (3632 : NodeIndex) = true := by
  decide +kernel

private theorem node3633 : checkNode (3633 : NodeIndex) = true := by
  decide +kernel

private theorem node3634 : checkNode (3634 : NodeIndex) = true := by
  decide +kernel

private theorem node3635 : checkNode (3635 : NodeIndex) = true := by
  decide +kernel

private theorem node3636 : checkNode (3636 : NodeIndex) = true := by
  decide +kernel

private theorem node3637 : checkNode (3637 : NodeIndex) = true := by
  decide +kernel

private theorem node3638 : checkNode (3638 : NodeIndex) = true := by
  decide +kernel

private theorem node3639 : checkNode (3639 : NodeIndex) = true := by
  decide +kernel

private theorem node3640 : checkNode (3640 : NodeIndex) = true := by
  decide +kernel

private theorem node3641 : checkNode (3641 : NodeIndex) = true := by
  decide +kernel

private theorem node3642 : checkNode (3642 : NodeIndex) = true := by
  decide +kernel

private theorem node3643 : checkNode (3643 : NodeIndex) = true := by
  decide +kernel

private theorem node3644 : checkNode (3644 : NodeIndex) = true := by
  decide +kernel

private theorem node3645 : checkNode (3645 : NodeIndex) = true := by
  decide +kernel

private theorem node3646 : checkNode (3646 : NodeIndex) = true := by
  decide +kernel

private theorem node3647 : checkNode (3647 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock113 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (3616 + i.val)) = true := by
  fin_cases i
  · exact node3616
  · exact node3617
  · exact node3618
  · exact node3619
  · exact node3620
  · exact node3621
  · exact node3622
  · exact node3623
  · exact node3624
  · exact node3625
  · exact node3626
  · exact node3627
  · exact node3628
  · exact node3629
  · exact node3630
  · exact node3631
  · exact node3632
  · exact node3633
  · exact node3634
  · exact node3635
  · exact node3636
  · exact node3637
  · exact node3638
  · exact node3639
  · exact node3640
  · exact node3641
  · exact node3642
  · exact node3643
  · exact node3644
  · exact node3645
  · exact node3646
  · exact node3647

end Brent.Paper2.JetCertificate
