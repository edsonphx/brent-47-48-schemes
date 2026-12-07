import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4992,5005). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4992 : checkNode (4992 : NodeIndex) = true := by
  decide +kernel

private theorem node4993 : checkNode (4993 : NodeIndex) = true := by
  decide +kernel

private theorem node4994 : checkNode (4994 : NodeIndex) = true := by
  decide +kernel

private theorem node4995 : checkNode (4995 : NodeIndex) = true := by
  decide +kernel

private theorem node4996 : checkNode (4996 : NodeIndex) = true := by
  decide +kernel

private theorem node4997 : checkNode (4997 : NodeIndex) = true := by
  decide +kernel

private theorem node4998 : checkNode (4998 : NodeIndex) = true := by
  decide +kernel

private theorem node4999 : checkNode (4999 : NodeIndex) = true := by
  decide +kernel

private theorem node5000 : checkNode (5000 : NodeIndex) = true := by
  decide +kernel

private theorem node5001 : checkNode (5001 : NodeIndex) = true := by
  decide +kernel

private theorem node5002 : checkNode (5002 : NodeIndex) = true := by
  decide +kernel

private theorem node5003 : checkNode (5003 : NodeIndex) = true := by
  decide +kernel

private theorem node5004 : checkNode (5004 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock156 (i : Fin 13) :
    checkNode (Fin.ofNat 5005 (4992 + i.val)) = true := by
  fin_cases i
  · exact node4992
  · exact node4993
  · exact node4994
  · exact node4995
  · exact node4996
  · exact node4997
  · exact node4998
  · exact node4999
  · exact node5000
  · exact node5001
  · exact node5002
  · exact node5003
  · exact node5004

end Brent.Paper2.JetCertificate
