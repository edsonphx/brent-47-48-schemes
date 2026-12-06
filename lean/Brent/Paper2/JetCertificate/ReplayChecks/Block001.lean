import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [32,64). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0032 : checkNode (32 : NodeIndex) = true := by
  decide +kernel

private theorem node0033 : checkNode (33 : NodeIndex) = true := by
  decide +kernel

private theorem node0034 : checkNode (34 : NodeIndex) = true := by
  decide +kernel

private theorem node0035 : checkNode (35 : NodeIndex) = true := by
  decide +kernel

private theorem node0036 : checkNode (36 : NodeIndex) = true := by
  decide +kernel

private theorem node0037 : checkNode (37 : NodeIndex) = true := by
  decide +kernel

private theorem node0038 : checkNode (38 : NodeIndex) = true := by
  decide +kernel

private theorem node0039 : checkNode (39 : NodeIndex) = true := by
  decide +kernel

private theorem node0040 : checkNode (40 : NodeIndex) = true := by
  decide +kernel

private theorem node0041 : checkNode (41 : NodeIndex) = true := by
  decide +kernel

private theorem node0042 : checkNode (42 : NodeIndex) = true := by
  decide +kernel

private theorem node0043 : checkNode (43 : NodeIndex) = true := by
  decide +kernel

private theorem node0044 : checkNode (44 : NodeIndex) = true := by
  decide +kernel

private theorem node0045 : checkNode (45 : NodeIndex) = true := by
  decide +kernel

private theorem node0046 : checkNode (46 : NodeIndex) = true := by
  decide +kernel

private theorem node0047 : checkNode (47 : NodeIndex) = true := by
  decide +kernel

private theorem node0048 : checkNode (48 : NodeIndex) = true := by
  decide +kernel

private theorem node0049 : checkNode (49 : NodeIndex) = true := by
  decide +kernel

private theorem node0050 : checkNode (50 : NodeIndex) = true := by
  decide +kernel

private theorem node0051 : checkNode (51 : NodeIndex) = true := by
  decide +kernel

private theorem node0052 : checkNode (52 : NodeIndex) = true := by
  decide +kernel

private theorem node0053 : checkNode (53 : NodeIndex) = true := by
  decide +kernel

private theorem node0054 : checkNode (54 : NodeIndex) = true := by
  decide +kernel

private theorem node0055 : checkNode (55 : NodeIndex) = true := by
  decide +kernel

private theorem node0056 : checkNode (56 : NodeIndex) = true := by
  decide +kernel

private theorem node0057 : checkNode (57 : NodeIndex) = true := by
  decide +kernel

private theorem node0058 : checkNode (58 : NodeIndex) = true := by
  decide +kernel

private theorem node0059 : checkNode (59 : NodeIndex) = true := by
  decide +kernel

private theorem node0060 : checkNode (60 : NodeIndex) = true := by
  decide +kernel

private theorem node0061 : checkNode (61 : NodeIndex) = true := by
  decide +kernel

private theorem node0062 : checkNode (62 : NodeIndex) = true := by
  decide +kernel

private theorem node0063 : checkNode (63 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock001 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (32 + i.val)) = true := by
  fin_cases i
  · exact node0032
  · exact node0033
  · exact node0034
  · exact node0035
  · exact node0036
  · exact node0037
  · exact node0038
  · exact node0039
  · exact node0040
  · exact node0041
  · exact node0042
  · exact node0043
  · exact node0044
  · exact node0045
  · exact node0046
  · exact node0047
  · exact node0048
  · exact node0049
  · exact node0050
  · exact node0051
  · exact node0052
  · exact node0053
  · exact node0054
  · exact node0055
  · exact node0056
  · exact node0057
  · exact node0058
  · exact node0059
  · exact node0060
  · exact node0061
  · exact node0062
  · exact node0063

end Brent.Paper2.JetCertificate
