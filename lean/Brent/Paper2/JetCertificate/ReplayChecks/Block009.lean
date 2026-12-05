import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [288,320). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0288 : checkNode (288 : NodeIndex) = true := by
  decide +kernel

private theorem node0289 : checkNode (289 : NodeIndex) = true := by
  decide +kernel

private theorem node0290 : checkNode (290 : NodeIndex) = true := by
  decide +kernel

private theorem node0291 : checkNode (291 : NodeIndex) = true := by
  decide +kernel

private theorem node0292 : checkNode (292 : NodeIndex) = true := by
  decide +kernel

private theorem node0293 : checkNode (293 : NodeIndex) = true := by
  decide +kernel

private theorem node0294 : checkNode (294 : NodeIndex) = true := by
  decide +kernel

private theorem node0295 : checkNode (295 : NodeIndex) = true := by
  decide +kernel

private theorem node0296 : checkNode (296 : NodeIndex) = true := by
  decide +kernel

private theorem node0297 : checkNode (297 : NodeIndex) = true := by
  decide +kernel

private theorem node0298 : checkNode (298 : NodeIndex) = true := by
  decide +kernel

private theorem node0299 : checkNode (299 : NodeIndex) = true := by
  decide +kernel

private theorem node0300 : checkNode (300 : NodeIndex) = true := by
  decide +kernel

private theorem node0301 : checkNode (301 : NodeIndex) = true := by
  decide +kernel

private theorem node0302 : checkNode (302 : NodeIndex) = true := by
  decide +kernel

private theorem node0303 : checkNode (303 : NodeIndex) = true := by
  decide +kernel

private theorem node0304 : checkNode (304 : NodeIndex) = true := by
  decide +kernel

private theorem node0305 : checkNode (305 : NodeIndex) = true := by
  decide +kernel

private theorem node0306 : checkNode (306 : NodeIndex) = true := by
  decide +kernel

private theorem node0307 : checkNode (307 : NodeIndex) = true := by
  decide +kernel

private theorem node0308 : checkNode (308 : NodeIndex) = true := by
  decide +kernel

private theorem node0309 : checkNode (309 : NodeIndex) = true := by
  decide +kernel

private theorem node0310 : checkNode (310 : NodeIndex) = true := by
  decide +kernel

private theorem node0311 : checkNode (311 : NodeIndex) = true := by
  decide +kernel

private theorem node0312 : checkNode (312 : NodeIndex) = true := by
  decide +kernel

private theorem node0313 : checkNode (313 : NodeIndex) = true := by
  decide +kernel

private theorem node0314 : checkNode (314 : NodeIndex) = true := by
  decide +kernel

private theorem node0315 : checkNode (315 : NodeIndex) = true := by
  decide +kernel

private theorem node0316 : checkNode (316 : NodeIndex) = true := by
  decide +kernel

private theorem node0317 : checkNode (317 : NodeIndex) = true := by
  decide +kernel

private theorem node0318 : checkNode (318 : NodeIndex) = true := by
  decide +kernel

private theorem node0319 : checkNode (319 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock009 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (288 + i.val)) = true := by
  fin_cases i
  · exact node0288
  · exact node0289
  · exact node0290
  · exact node0291
  · exact node0292
  · exact node0293
  · exact node0294
  · exact node0295
  · exact node0296
  · exact node0297
  · exact node0298
  · exact node0299
  · exact node0300
  · exact node0301
  · exact node0302
  · exact node0303
  · exact node0304
  · exact node0305
  · exact node0306
  · exact node0307
  · exact node0308
  · exact node0309
  · exact node0310
  · exact node0311
  · exact node0312
  · exact node0313
  · exact node0314
  · exact node0315
  · exact node0316
  · exact node0317
  · exact node0318
  · exact node0319

end Brent.Paper2.JetCertificate
