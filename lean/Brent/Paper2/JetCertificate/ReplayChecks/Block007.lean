import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [224,256). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0224 : checkNode (224 : NodeIndex) = true := by
  decide +kernel

private theorem node0225 : checkNode (225 : NodeIndex) = true := by
  decide +kernel

private theorem node0226 : checkNode (226 : NodeIndex) = true := by
  decide +kernel

private theorem node0227 : checkNode (227 : NodeIndex) = true := by
  decide +kernel

private theorem node0228 : checkNode (228 : NodeIndex) = true := by
  decide +kernel

private theorem node0229 : checkNode (229 : NodeIndex) = true := by
  decide +kernel

private theorem node0230 : checkNode (230 : NodeIndex) = true := by
  decide +kernel

private theorem node0231 : checkNode (231 : NodeIndex) = true := by
  decide +kernel

private theorem node0232 : checkNode (232 : NodeIndex) = true := by
  decide +kernel

private theorem node0233 : checkNode (233 : NodeIndex) = true := by
  decide +kernel

private theorem node0234 : checkNode (234 : NodeIndex) = true := by
  decide +kernel

private theorem node0235 : checkNode (235 : NodeIndex) = true := by
  decide +kernel

private theorem node0236 : checkNode (236 : NodeIndex) = true := by
  decide +kernel

private theorem node0237 : checkNode (237 : NodeIndex) = true := by
  decide +kernel

private theorem node0238 : checkNode (238 : NodeIndex) = true := by
  decide +kernel

private theorem node0239 : checkNode (239 : NodeIndex) = true := by
  decide +kernel

private theorem node0240 : checkNode (240 : NodeIndex) = true := by
  decide +kernel

private theorem node0241 : checkNode (241 : NodeIndex) = true := by
  decide +kernel

private theorem node0242 : checkNode (242 : NodeIndex) = true := by
  decide +kernel

private theorem node0243 : checkNode (243 : NodeIndex) = true := by
  decide +kernel

private theorem node0244 : checkNode (244 : NodeIndex) = true := by
  decide +kernel

private theorem node0245 : checkNode (245 : NodeIndex) = true := by
  decide +kernel

private theorem node0246 : checkNode (246 : NodeIndex) = true := by
  decide +kernel

private theorem node0247 : checkNode (247 : NodeIndex) = true := by
  decide +kernel

private theorem node0248 : checkNode (248 : NodeIndex) = true := by
  decide +kernel

private theorem node0249 : checkNode (249 : NodeIndex) = true := by
  decide +kernel

private theorem node0250 : checkNode (250 : NodeIndex) = true := by
  decide +kernel

private theorem node0251 : checkNode (251 : NodeIndex) = true := by
  decide +kernel

private theorem node0252 : checkNode (252 : NodeIndex) = true := by
  decide +kernel

private theorem node0253 : checkNode (253 : NodeIndex) = true := by
  decide +kernel

private theorem node0254 : checkNode (254 : NodeIndex) = true := by
  decide +kernel

private theorem node0255 : checkNode (255 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock007 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (224 + i.val)) = true := by
  fin_cases i
  · exact node0224
  · exact node0225
  · exact node0226
  · exact node0227
  · exact node0228
  · exact node0229
  · exact node0230
  · exact node0231
  · exact node0232
  · exact node0233
  · exact node0234
  · exact node0235
  · exact node0236
  · exact node0237
  · exact node0238
  · exact node0239
  · exact node0240
  · exact node0241
  · exact node0242
  · exact node0243
  · exact node0244
  · exact node0245
  · exact node0246
  · exact node0247
  · exact node0248
  · exact node0249
  · exact node0250
  · exact node0251
  · exact node0252
  · exact node0253
  · exact node0254
  · exact node0255

end Brent.Paper2.JetCertificate
