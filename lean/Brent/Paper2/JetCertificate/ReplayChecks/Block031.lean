import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [992,1024). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0992 : checkNode (992 : NodeIndex) = true := by
  decide +kernel

private theorem node0993 : checkNode (993 : NodeIndex) = true := by
  decide +kernel

private theorem node0994 : checkNode (994 : NodeIndex) = true := by
  decide +kernel

private theorem node0995 : checkNode (995 : NodeIndex) = true := by
  decide +kernel

private theorem node0996 : checkNode (996 : NodeIndex) = true := by
  decide +kernel

private theorem node0997 : checkNode (997 : NodeIndex) = true := by
  decide +kernel

private theorem node0998 : checkNode (998 : NodeIndex) = true := by
  decide +kernel

private theorem node0999 : checkNode (999 : NodeIndex) = true := by
  decide +kernel

private theorem node1000 : checkNode (1000 : NodeIndex) = true := by
  decide +kernel

private theorem node1001 : checkNode (1001 : NodeIndex) = true := by
  decide +kernel

private theorem node1002 : checkNode (1002 : NodeIndex) = true := by
  decide +kernel

private theorem node1003 : checkNode (1003 : NodeIndex) = true := by
  decide +kernel

private theorem node1004 : checkNode (1004 : NodeIndex) = true := by
  decide +kernel

private theorem node1005 : checkNode (1005 : NodeIndex) = true := by
  decide +kernel

private theorem node1006 : checkNode (1006 : NodeIndex) = true := by
  decide +kernel

private theorem node1007 : checkNode (1007 : NodeIndex) = true := by
  decide +kernel

private theorem node1008 : checkNode (1008 : NodeIndex) = true := by
  decide +kernel

private theorem node1009 : checkNode (1009 : NodeIndex) = true := by
  decide +kernel

private theorem node1010 : checkNode (1010 : NodeIndex) = true := by
  decide +kernel

private theorem node1011 : checkNode (1011 : NodeIndex) = true := by
  decide +kernel

private theorem node1012 : checkNode (1012 : NodeIndex) = true := by
  decide +kernel

private theorem node1013 : checkNode (1013 : NodeIndex) = true := by
  decide +kernel

private theorem node1014 : checkNode (1014 : NodeIndex) = true := by
  decide +kernel

private theorem node1015 : checkNode (1015 : NodeIndex) = true := by
  decide +kernel

private theorem node1016 : checkNode (1016 : NodeIndex) = true := by
  decide +kernel

private theorem node1017 : checkNode (1017 : NodeIndex) = true := by
  decide +kernel

private theorem node1018 : checkNode (1018 : NodeIndex) = true := by
  decide +kernel

private theorem node1019 : checkNode (1019 : NodeIndex) = true := by
  decide +kernel

private theorem node1020 : checkNode (1020 : NodeIndex) = true := by
  decide +kernel

private theorem node1021 : checkNode (1021 : NodeIndex) = true := by
  decide +kernel

private theorem node1022 : checkNode (1022 : NodeIndex) = true := by
  decide +kernel

private theorem node1023 : checkNode (1023 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock031 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (992 + i.val)) = true := by
  fin_cases i
  · exact node0992
  · exact node0993
  · exact node0994
  · exact node0995
  · exact node0996
  · exact node0997
  · exact node0998
  · exact node0999
  · exact node1000
  · exact node1001
  · exact node1002
  · exact node1003
  · exact node1004
  · exact node1005
  · exact node1006
  · exact node1007
  · exact node1008
  · exact node1009
  · exact node1010
  · exact node1011
  · exact node1012
  · exact node1013
  · exact node1014
  · exact node1015
  · exact node1016
  · exact node1017
  · exact node1018
  · exact node1019
  · exact node1020
  · exact node1021
  · exact node1022
  · exact node1023

end Brent.Paper2.JetCertificate
