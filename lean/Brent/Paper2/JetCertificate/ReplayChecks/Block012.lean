import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [384,416). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0384 : checkNode (384 : NodeIndex) = true := by
  decide +kernel

private theorem node0385 : checkNode (385 : NodeIndex) = true := by
  decide +kernel

private theorem node0386 : checkNode (386 : NodeIndex) = true := by
  decide +kernel

private theorem node0387 : checkNode (387 : NodeIndex) = true := by
  decide +kernel

private theorem node0388 : checkNode (388 : NodeIndex) = true := by
  decide +kernel

private theorem node0389 : checkNode (389 : NodeIndex) = true := by
  decide +kernel

private theorem node0390 : checkNode (390 : NodeIndex) = true := by
  decide +kernel

private theorem node0391 : checkNode (391 : NodeIndex) = true := by
  decide +kernel

private theorem node0392 : checkNode (392 : NodeIndex) = true := by
  decide +kernel

private theorem node0393 : checkNode (393 : NodeIndex) = true := by
  decide +kernel

private theorem node0394 : checkNode (394 : NodeIndex) = true := by
  decide +kernel

private theorem node0395 : checkNode (395 : NodeIndex) = true := by
  decide +kernel

private theorem node0396 : checkNode (396 : NodeIndex) = true := by
  decide +kernel

private theorem node0397 : checkNode (397 : NodeIndex) = true := by
  decide +kernel

private theorem node0398 : checkNode (398 : NodeIndex) = true := by
  decide +kernel

private theorem node0399 : checkNode (399 : NodeIndex) = true := by
  decide +kernel

private theorem node0400 : checkNode (400 : NodeIndex) = true := by
  decide +kernel

private theorem node0401 : checkNode (401 : NodeIndex) = true := by
  decide +kernel

private theorem node0402 : checkNode (402 : NodeIndex) = true := by
  decide +kernel

private theorem node0403 : checkNode (403 : NodeIndex) = true := by
  decide +kernel

private theorem node0404 : checkNode (404 : NodeIndex) = true := by
  decide +kernel

private theorem node0405 : checkNode (405 : NodeIndex) = true := by
  decide +kernel

private theorem node0406 : checkNode (406 : NodeIndex) = true := by
  decide +kernel

private theorem node0407 : checkNode (407 : NodeIndex) = true := by
  decide +kernel

private theorem node0408 : checkNode (408 : NodeIndex) = true := by
  decide +kernel

private theorem node0409 : checkNode (409 : NodeIndex) = true := by
  decide +kernel

private theorem node0410 : checkNode (410 : NodeIndex) = true := by
  decide +kernel

private theorem node0411 : checkNode (411 : NodeIndex) = true := by
  decide +kernel

private theorem node0412 : checkNode (412 : NodeIndex) = true := by
  decide +kernel

private theorem node0413 : checkNode (413 : NodeIndex) = true := by
  decide +kernel

private theorem node0414 : checkNode (414 : NodeIndex) = true := by
  decide +kernel

private theorem node0415 : checkNode (415 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock012 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (384 + i.val)) = true := by
  fin_cases i
  · exact node0384
  · exact node0385
  · exact node0386
  · exact node0387
  · exact node0388
  · exact node0389
  · exact node0390
  · exact node0391
  · exact node0392
  · exact node0393
  · exact node0394
  · exact node0395
  · exact node0396
  · exact node0397
  · exact node0398
  · exact node0399
  · exact node0400
  · exact node0401
  · exact node0402
  · exact node0403
  · exact node0404
  · exact node0405
  · exact node0406
  · exact node0407
  · exact node0408
  · exact node0409
  · exact node0410
  · exact node0411
  · exact node0412
  · exact node0413
  · exact node0414
  · exact node0415

end Brent.Paper2.JetCertificate
