import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [320,352). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0320 : checkNode (320 : NodeIndex) = true := by
  decide +kernel

private theorem node0321 : checkNode (321 : NodeIndex) = true := by
  decide +kernel

private theorem node0322 : checkNode (322 : NodeIndex) = true := by
  decide +kernel

private theorem node0323 : checkNode (323 : NodeIndex) = true := by
  decide +kernel

private theorem node0324 : checkNode (324 : NodeIndex) = true := by
  decide +kernel

private theorem node0325 : checkNode (325 : NodeIndex) = true := by
  decide +kernel

private theorem node0326 : checkNode (326 : NodeIndex) = true := by
  decide +kernel

private theorem node0327 : checkNode (327 : NodeIndex) = true := by
  decide +kernel

private theorem node0328 : checkNode (328 : NodeIndex) = true := by
  decide +kernel

private theorem node0329 : checkNode (329 : NodeIndex) = true := by
  decide +kernel

private theorem node0330 : checkNode (330 : NodeIndex) = true := by
  decide +kernel

private theorem node0331 : checkNode (331 : NodeIndex) = true := by
  decide +kernel

private theorem node0332 : checkNode (332 : NodeIndex) = true := by
  decide +kernel

private theorem node0333 : checkNode (333 : NodeIndex) = true := by
  decide +kernel

private theorem node0334 : checkNode (334 : NodeIndex) = true := by
  decide +kernel

private theorem node0335 : checkNode (335 : NodeIndex) = true := by
  decide +kernel

private theorem node0336 : checkNode (336 : NodeIndex) = true := by
  decide +kernel

private theorem node0337 : checkNode (337 : NodeIndex) = true := by
  decide +kernel

private theorem node0338 : checkNode (338 : NodeIndex) = true := by
  decide +kernel

private theorem node0339 : checkNode (339 : NodeIndex) = true := by
  decide +kernel

private theorem node0340 : checkNode (340 : NodeIndex) = true := by
  decide +kernel

private theorem node0341 : checkNode (341 : NodeIndex) = true := by
  decide +kernel

private theorem node0342 : checkNode (342 : NodeIndex) = true := by
  decide +kernel

private theorem node0343 : checkNode (343 : NodeIndex) = true := by
  decide +kernel

private theorem node0344 : checkNode (344 : NodeIndex) = true := by
  decide +kernel

private theorem node0345 : checkNode (345 : NodeIndex) = true := by
  decide +kernel

private theorem node0346 : checkNode (346 : NodeIndex) = true := by
  decide +kernel

private theorem node0347 : checkNode (347 : NodeIndex) = true := by
  decide +kernel

private theorem node0348 : checkNode (348 : NodeIndex) = true := by
  decide +kernel

private theorem node0349 : checkNode (349 : NodeIndex) = true := by
  decide +kernel

private theorem node0350 : checkNode (350 : NodeIndex) = true := by
  decide +kernel

private theorem node0351 : checkNode (351 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock010 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (320 + i.val)) = true := by
  fin_cases i
  · exact node0320
  · exact node0321
  · exact node0322
  · exact node0323
  · exact node0324
  · exact node0325
  · exact node0326
  · exact node0327
  · exact node0328
  · exact node0329
  · exact node0330
  · exact node0331
  · exact node0332
  · exact node0333
  · exact node0334
  · exact node0335
  · exact node0336
  · exact node0337
  · exact node0338
  · exact node0339
  · exact node0340
  · exact node0341
  · exact node0342
  · exact node0343
  · exact node0344
  · exact node0345
  · exact node0346
  · exact node0347
  · exact node0348
  · exact node0349
  · exact node0350
  · exact node0351

end Brent.Paper2.JetCertificate
