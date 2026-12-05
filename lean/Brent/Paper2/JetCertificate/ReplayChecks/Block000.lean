import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [0,32). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0000 : checkNode (0 : NodeIndex) = true := by
  decide +kernel

private theorem node0001 : checkNode (1 : NodeIndex) = true := by
  decide +kernel

private theorem node0002 : checkNode (2 : NodeIndex) = true := by
  decide +kernel

private theorem node0003 : checkNode (3 : NodeIndex) = true := by
  decide +kernel

private theorem node0004 : checkNode (4 : NodeIndex) = true := by
  decide +kernel

private theorem node0005 : checkNode (5 : NodeIndex) = true := by
  decide +kernel

private theorem node0006 : checkNode (6 : NodeIndex) = true := by
  decide +kernel

private theorem node0007 : checkNode (7 : NodeIndex) = true := by
  decide +kernel

private theorem node0008 : checkNode (8 : NodeIndex) = true := by
  decide +kernel

private theorem node0009 : checkNode (9 : NodeIndex) = true := by
  decide +kernel

private theorem node0010 : checkNode (10 : NodeIndex) = true := by
  decide +kernel

private theorem node0011 : checkNode (11 : NodeIndex) = true := by
  decide +kernel

private theorem node0012 : checkNode (12 : NodeIndex) = true := by
  decide +kernel

private theorem node0013 : checkNode (13 : NodeIndex) = true := by
  decide +kernel

private theorem node0014 : checkNode (14 : NodeIndex) = true := by
  decide +kernel

private theorem node0015 : checkNode (15 : NodeIndex) = true := by
  decide +kernel

private theorem node0016 : checkNode (16 : NodeIndex) = true := by
  decide +kernel

private theorem node0017 : checkNode (17 : NodeIndex) = true := by
  decide +kernel

private theorem node0018 : checkNode (18 : NodeIndex) = true := by
  decide +kernel

private theorem node0019 : checkNode (19 : NodeIndex) = true := by
  decide +kernel

private theorem node0020 : checkNode (20 : NodeIndex) = true := by
  decide +kernel

private theorem node0021 : checkNode (21 : NodeIndex) = true := by
  decide +kernel

private theorem node0022 : checkNode (22 : NodeIndex) = true := by
  decide +kernel

private theorem node0023 : checkNode (23 : NodeIndex) = true := by
  decide +kernel

private theorem node0024 : checkNode (24 : NodeIndex) = true := by
  decide +kernel

private theorem node0025 : checkNode (25 : NodeIndex) = true := by
  decide +kernel

private theorem node0026 : checkNode (26 : NodeIndex) = true := by
  decide +kernel

private theorem node0027 : checkNode (27 : NodeIndex) = true := by
  decide +kernel

private theorem node0028 : checkNode (28 : NodeIndex) = true := by
  decide +kernel

private theorem node0029 : checkNode (29 : NodeIndex) = true := by
  decide +kernel

private theorem node0030 : checkNode (30 : NodeIndex) = true := by
  decide +kernel

private theorem node0031 : checkNode (31 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock000 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (0 + i.val)) = true := by
  fin_cases i
  · exact node0000
  · exact node0001
  · exact node0002
  · exact node0003
  · exact node0004
  · exact node0005
  · exact node0006
  · exact node0007
  · exact node0008
  · exact node0009
  · exact node0010
  · exact node0011
  · exact node0012
  · exact node0013
  · exact node0014
  · exact node0015
  · exact node0016
  · exact node0017
  · exact node0018
  · exact node0019
  · exact node0020
  · exact node0021
  · exact node0022
  · exact node0023
  · exact node0024
  · exact node0025
  · exact node0026
  · exact node0027
  · exact node0028
  · exact node0029
  · exact node0030
  · exact node0031

end Brent.Paper2.JetCertificate
