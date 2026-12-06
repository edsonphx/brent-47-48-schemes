import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [352,384). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0352 : checkNode (352 : NodeIndex) = true := by
  decide +kernel

private theorem node0353 : checkNode (353 : NodeIndex) = true := by
  decide +kernel

private theorem node0354 : checkNode (354 : NodeIndex) = true := by
  decide +kernel

private theorem node0355 : checkNode (355 : NodeIndex) = true := by
  decide +kernel

private theorem node0356 : checkNode (356 : NodeIndex) = true := by
  decide +kernel

private theorem node0357 : checkNode (357 : NodeIndex) = true := by
  decide +kernel

private theorem node0358 : checkNode (358 : NodeIndex) = true := by
  decide +kernel

private theorem node0359 : checkNode (359 : NodeIndex) = true := by
  decide +kernel

private theorem node0360 : checkNode (360 : NodeIndex) = true := by
  decide +kernel

private theorem node0361 : checkNode (361 : NodeIndex) = true := by
  decide +kernel

private theorem node0362 : checkNode (362 : NodeIndex) = true := by
  decide +kernel

private theorem node0363 : checkNode (363 : NodeIndex) = true := by
  decide +kernel

private theorem node0364 : checkNode (364 : NodeIndex) = true := by
  decide +kernel

private theorem node0365 : checkNode (365 : NodeIndex) = true := by
  decide +kernel

private theorem node0366 : checkNode (366 : NodeIndex) = true := by
  decide +kernel

private theorem node0367 : checkNode (367 : NodeIndex) = true := by
  decide +kernel

private theorem node0368 : checkNode (368 : NodeIndex) = true := by
  decide +kernel

private theorem node0369 : checkNode (369 : NodeIndex) = true := by
  decide +kernel

private theorem node0370 : checkNode (370 : NodeIndex) = true := by
  decide +kernel

private theorem node0371 : checkNode (371 : NodeIndex) = true := by
  decide +kernel

private theorem node0372 : checkNode (372 : NodeIndex) = true := by
  decide +kernel

private theorem node0373 : checkNode (373 : NodeIndex) = true := by
  decide +kernel

private theorem node0374 : checkNode (374 : NodeIndex) = true := by
  decide +kernel

private theorem node0375 : checkNode (375 : NodeIndex) = true := by
  decide +kernel

private theorem node0376 : checkNode (376 : NodeIndex) = true := by
  decide +kernel

private theorem node0377 : checkNode (377 : NodeIndex) = true := by
  decide +kernel

private theorem node0378 : checkNode (378 : NodeIndex) = true := by
  decide +kernel

private theorem node0379 : checkNode (379 : NodeIndex) = true := by
  decide +kernel

private theorem node0380 : checkNode (380 : NodeIndex) = true := by
  decide +kernel

private theorem node0381 : checkNode (381 : NodeIndex) = true := by
  decide +kernel

private theorem node0382 : checkNode (382 : NodeIndex) = true := by
  decide +kernel

private theorem node0383 : checkNode (383 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock011 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (352 + i.val)) = true := by
  fin_cases i
  · exact node0352
  · exact node0353
  · exact node0354
  · exact node0355
  · exact node0356
  · exact node0357
  · exact node0358
  · exact node0359
  · exact node0360
  · exact node0361
  · exact node0362
  · exact node0363
  · exact node0364
  · exact node0365
  · exact node0366
  · exact node0367
  · exact node0368
  · exact node0369
  · exact node0370
  · exact node0371
  · exact node0372
  · exact node0373
  · exact node0374
  · exact node0375
  · exact node0376
  · exact node0377
  · exact node0378
  · exact node0379
  · exact node0380
  · exact node0381
  · exact node0382
  · exact node0383

end Brent.Paper2.JetCertificate
