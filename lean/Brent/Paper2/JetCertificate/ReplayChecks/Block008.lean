import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [256,288). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0256 : checkNode (256 : NodeIndex) = true := by
  decide +kernel

private theorem node0257 : checkNode (257 : NodeIndex) = true := by
  decide +kernel

private theorem node0258 : checkNode (258 : NodeIndex) = true := by
  decide +kernel

private theorem node0259 : checkNode (259 : NodeIndex) = true := by
  decide +kernel

private theorem node0260 : checkNode (260 : NodeIndex) = true := by
  decide +kernel

private theorem node0261 : checkNode (261 : NodeIndex) = true := by
  decide +kernel

private theorem node0262 : checkNode (262 : NodeIndex) = true := by
  decide +kernel

private theorem node0263 : checkNode (263 : NodeIndex) = true := by
  decide +kernel

private theorem node0264 : checkNode (264 : NodeIndex) = true := by
  decide +kernel

private theorem node0265 : checkNode (265 : NodeIndex) = true := by
  decide +kernel

private theorem node0266 : checkNode (266 : NodeIndex) = true := by
  decide +kernel

private theorem node0267 : checkNode (267 : NodeIndex) = true := by
  decide +kernel

private theorem node0268 : checkNode (268 : NodeIndex) = true := by
  decide +kernel

private theorem node0269 : checkNode (269 : NodeIndex) = true := by
  decide +kernel

private theorem node0270 : checkNode (270 : NodeIndex) = true := by
  decide +kernel

private theorem node0271 : checkNode (271 : NodeIndex) = true := by
  decide +kernel

private theorem node0272 : checkNode (272 : NodeIndex) = true := by
  decide +kernel

private theorem node0273 : checkNode (273 : NodeIndex) = true := by
  decide +kernel

private theorem node0274 : checkNode (274 : NodeIndex) = true := by
  decide +kernel

private theorem node0275 : checkNode (275 : NodeIndex) = true := by
  decide +kernel

private theorem node0276 : checkNode (276 : NodeIndex) = true := by
  decide +kernel

private theorem node0277 : checkNode (277 : NodeIndex) = true := by
  decide +kernel

private theorem node0278 : checkNode (278 : NodeIndex) = true := by
  decide +kernel

private theorem node0279 : checkNode (279 : NodeIndex) = true := by
  decide +kernel

private theorem node0280 : checkNode (280 : NodeIndex) = true := by
  decide +kernel

private theorem node0281 : checkNode (281 : NodeIndex) = true := by
  decide +kernel

private theorem node0282 : checkNode (282 : NodeIndex) = true := by
  decide +kernel

private theorem node0283 : checkNode (283 : NodeIndex) = true := by
  decide +kernel

private theorem node0284 : checkNode (284 : NodeIndex) = true := by
  decide +kernel

private theorem node0285 : checkNode (285 : NodeIndex) = true := by
  decide +kernel

private theorem node0286 : checkNode (286 : NodeIndex) = true := by
  decide +kernel

private theorem node0287 : checkNode (287 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock008 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (256 + i.val)) = true := by
  fin_cases i
  · exact node0256
  · exact node0257
  · exact node0258
  · exact node0259
  · exact node0260
  · exact node0261
  · exact node0262
  · exact node0263
  · exact node0264
  · exact node0265
  · exact node0266
  · exact node0267
  · exact node0268
  · exact node0269
  · exact node0270
  · exact node0271
  · exact node0272
  · exact node0273
  · exact node0274
  · exact node0275
  · exact node0276
  · exact node0277
  · exact node0278
  · exact node0279
  · exact node0280
  · exact node0281
  · exact node0282
  · exact node0283
  · exact node0284
  · exact node0285
  · exact node0286
  · exact node0287

end Brent.Paper2.JetCertificate
