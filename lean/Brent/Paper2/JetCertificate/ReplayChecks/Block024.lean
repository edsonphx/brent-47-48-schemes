import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [768,800). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0768 : checkNode (768 : NodeIndex) = true := by
  decide +kernel

private theorem node0769 : checkNode (769 : NodeIndex) = true := by
  decide +kernel

private theorem node0770 : checkNode (770 : NodeIndex) = true := by
  decide +kernel

private theorem node0771 : checkNode (771 : NodeIndex) = true := by
  decide +kernel

private theorem node0772 : checkNode (772 : NodeIndex) = true := by
  decide +kernel

private theorem node0773 : checkNode (773 : NodeIndex) = true := by
  decide +kernel

private theorem node0774 : checkNode (774 : NodeIndex) = true := by
  decide +kernel

private theorem node0775 : checkNode (775 : NodeIndex) = true := by
  decide +kernel

private theorem node0776 : checkNode (776 : NodeIndex) = true := by
  decide +kernel

private theorem node0777 : checkNode (777 : NodeIndex) = true := by
  decide +kernel

private theorem node0778 : checkNode (778 : NodeIndex) = true := by
  decide +kernel

private theorem node0779 : checkNode (779 : NodeIndex) = true := by
  decide +kernel

private theorem node0780 : checkNode (780 : NodeIndex) = true := by
  decide +kernel

private theorem node0781 : checkNode (781 : NodeIndex) = true := by
  decide +kernel

private theorem node0782 : checkNode (782 : NodeIndex) = true := by
  decide +kernel

private theorem node0783 : checkNode (783 : NodeIndex) = true := by
  decide +kernel

private theorem node0784 : checkNode (784 : NodeIndex) = true := by
  decide +kernel

private theorem node0785 : checkNode (785 : NodeIndex) = true := by
  decide +kernel

private theorem node0786 : checkNode (786 : NodeIndex) = true := by
  decide +kernel

private theorem node0787 : checkNode (787 : NodeIndex) = true := by
  decide +kernel

private theorem node0788 : checkNode (788 : NodeIndex) = true := by
  decide +kernel

private theorem node0789 : checkNode (789 : NodeIndex) = true := by
  decide +kernel

private theorem node0790 : checkNode (790 : NodeIndex) = true := by
  decide +kernel

private theorem node0791 : checkNode (791 : NodeIndex) = true := by
  decide +kernel

private theorem node0792 : checkNode (792 : NodeIndex) = true := by
  decide +kernel

private theorem node0793 : checkNode (793 : NodeIndex) = true := by
  decide +kernel

private theorem node0794 : checkNode (794 : NodeIndex) = true := by
  decide +kernel

private theorem node0795 : checkNode (795 : NodeIndex) = true := by
  decide +kernel

private theorem node0796 : checkNode (796 : NodeIndex) = true := by
  decide +kernel

private theorem node0797 : checkNode (797 : NodeIndex) = true := by
  decide +kernel

private theorem node0798 : checkNode (798 : NodeIndex) = true := by
  decide +kernel

private theorem node0799 : checkNode (799 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock024 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (768 + i.val)) = true := by
  fin_cases i
  · exact node0768
  · exact node0769
  · exact node0770
  · exact node0771
  · exact node0772
  · exact node0773
  · exact node0774
  · exact node0775
  · exact node0776
  · exact node0777
  · exact node0778
  · exact node0779
  · exact node0780
  · exact node0781
  · exact node0782
  · exact node0783
  · exact node0784
  · exact node0785
  · exact node0786
  · exact node0787
  · exact node0788
  · exact node0789
  · exact node0790
  · exact node0791
  · exact node0792
  · exact node0793
  · exact node0794
  · exact node0795
  · exact node0796
  · exact node0797
  · exact node0798
  · exact node0799

end Brent.Paper2.JetCertificate
