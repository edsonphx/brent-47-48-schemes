import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [800,832). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0800 : checkNode (800 : NodeIndex) = true := by
  decide +kernel

private theorem node0801 : checkNode (801 : NodeIndex) = true := by
  decide +kernel

private theorem node0802 : checkNode (802 : NodeIndex) = true := by
  decide +kernel

private theorem node0803 : checkNode (803 : NodeIndex) = true := by
  decide +kernel

private theorem node0804 : checkNode (804 : NodeIndex) = true := by
  decide +kernel

private theorem node0805 : checkNode (805 : NodeIndex) = true := by
  decide +kernel

private theorem node0806 : checkNode (806 : NodeIndex) = true := by
  decide +kernel

private theorem node0807 : checkNode (807 : NodeIndex) = true := by
  decide +kernel

private theorem node0808 : checkNode (808 : NodeIndex) = true := by
  decide +kernel

private theorem node0809 : checkNode (809 : NodeIndex) = true := by
  decide +kernel

private theorem node0810 : checkNode (810 : NodeIndex) = true := by
  decide +kernel

private theorem node0811 : checkNode (811 : NodeIndex) = true := by
  decide +kernel

private theorem node0812 : checkNode (812 : NodeIndex) = true := by
  decide +kernel

private theorem node0813 : checkNode (813 : NodeIndex) = true := by
  decide +kernel

private theorem node0814 : checkNode (814 : NodeIndex) = true := by
  decide +kernel

private theorem node0815 : checkNode (815 : NodeIndex) = true := by
  decide +kernel

private theorem node0816 : checkNode (816 : NodeIndex) = true := by
  decide +kernel

private theorem node0817 : checkNode (817 : NodeIndex) = true := by
  decide +kernel

private theorem node0818 : checkNode (818 : NodeIndex) = true := by
  decide +kernel

private theorem node0819 : checkNode (819 : NodeIndex) = true := by
  decide +kernel

private theorem node0820 : checkNode (820 : NodeIndex) = true := by
  decide +kernel

private theorem node0821 : checkNode (821 : NodeIndex) = true := by
  decide +kernel

private theorem node0822 : checkNode (822 : NodeIndex) = true := by
  decide +kernel

private theorem node0823 : checkNode (823 : NodeIndex) = true := by
  decide +kernel

private theorem node0824 : checkNode (824 : NodeIndex) = true := by
  decide +kernel

private theorem node0825 : checkNode (825 : NodeIndex) = true := by
  decide +kernel

private theorem node0826 : checkNode (826 : NodeIndex) = true := by
  decide +kernel

private theorem node0827 : checkNode (827 : NodeIndex) = true := by
  decide +kernel

private theorem node0828 : checkNode (828 : NodeIndex) = true := by
  decide +kernel

private theorem node0829 : checkNode (829 : NodeIndex) = true := by
  decide +kernel

private theorem node0830 : checkNode (830 : NodeIndex) = true := by
  decide +kernel

private theorem node0831 : checkNode (831 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock025 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (800 + i.val)) = true := by
  fin_cases i
  · exact node0800
  · exact node0801
  · exact node0802
  · exact node0803
  · exact node0804
  · exact node0805
  · exact node0806
  · exact node0807
  · exact node0808
  · exact node0809
  · exact node0810
  · exact node0811
  · exact node0812
  · exact node0813
  · exact node0814
  · exact node0815
  · exact node0816
  · exact node0817
  · exact node0818
  · exact node0819
  · exact node0820
  · exact node0821
  · exact node0822
  · exact node0823
  · exact node0824
  · exact node0825
  · exact node0826
  · exact node0827
  · exact node0828
  · exact node0829
  · exact node0830
  · exact node0831

end Brent.Paper2.JetCertificate
