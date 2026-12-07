import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [192,224). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0192 : checkNode (192 : NodeIndex) = true := by
  decide +kernel

private theorem node0193 : checkNode (193 : NodeIndex) = true := by
  decide +kernel

private theorem node0194 : checkNode (194 : NodeIndex) = true := by
  decide +kernel

private theorem node0195 : checkNode (195 : NodeIndex) = true := by
  decide +kernel

private theorem node0196 : checkNode (196 : NodeIndex) = true := by
  decide +kernel

private theorem node0197 : checkNode (197 : NodeIndex) = true := by
  decide +kernel

private theorem node0198 : checkNode (198 : NodeIndex) = true := by
  decide +kernel

private theorem node0199 : checkNode (199 : NodeIndex) = true := by
  decide +kernel

private theorem node0200 : checkNode (200 : NodeIndex) = true := by
  decide +kernel

private theorem node0201 : checkNode (201 : NodeIndex) = true := by
  decide +kernel

private theorem node0202 : checkNode (202 : NodeIndex) = true := by
  decide +kernel

private theorem node0203 : checkNode (203 : NodeIndex) = true := by
  decide +kernel

private theorem node0204 : checkNode (204 : NodeIndex) = true := by
  decide +kernel

private theorem node0205 : checkNode (205 : NodeIndex) = true := by
  decide +kernel

private theorem node0206 : checkNode (206 : NodeIndex) = true := by
  decide +kernel

private theorem node0207 : checkNode (207 : NodeIndex) = true := by
  decide +kernel

private theorem node0208 : checkNode (208 : NodeIndex) = true := by
  decide +kernel

private theorem node0209 : checkNode (209 : NodeIndex) = true := by
  decide +kernel

private theorem node0210 : checkNode (210 : NodeIndex) = true := by
  decide +kernel

private theorem node0211 : checkNode (211 : NodeIndex) = true := by
  decide +kernel

private theorem node0212 : checkNode (212 : NodeIndex) = true := by
  decide +kernel

private theorem node0213 : checkNode (213 : NodeIndex) = true := by
  decide +kernel

private theorem node0214 : checkNode (214 : NodeIndex) = true := by
  decide +kernel

private theorem node0215 : checkNode (215 : NodeIndex) = true := by
  decide +kernel

private theorem node0216 : checkNode (216 : NodeIndex) = true := by
  decide +kernel

private theorem node0217 : checkNode (217 : NodeIndex) = true := by
  decide +kernel

private theorem node0218 : checkNode (218 : NodeIndex) = true := by
  decide +kernel

private theorem node0219 : checkNode (219 : NodeIndex) = true := by
  decide +kernel

private theorem node0220 : checkNode (220 : NodeIndex) = true := by
  decide +kernel

private theorem node0221 : checkNode (221 : NodeIndex) = true := by
  decide +kernel

private theorem node0222 : checkNode (222 : NodeIndex) = true := by
  decide +kernel

private theorem node0223 : checkNode (223 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock006 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (192 + i.val)) = true := by
  fin_cases i
  · exact node0192
  · exact node0193
  · exact node0194
  · exact node0195
  · exact node0196
  · exact node0197
  · exact node0198
  · exact node0199
  · exact node0200
  · exact node0201
  · exact node0202
  · exact node0203
  · exact node0204
  · exact node0205
  · exact node0206
  · exact node0207
  · exact node0208
  · exact node0209
  · exact node0210
  · exact node0211
  · exact node0212
  · exact node0213
  · exact node0214
  · exact node0215
  · exact node0216
  · exact node0217
  · exact node0218
  · exact node0219
  · exact node0220
  · exact node0221
  · exact node0222
  · exact node0223

end Brent.Paper2.JetCertificate
