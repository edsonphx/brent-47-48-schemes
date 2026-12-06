import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4448,4480). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4448 : checkNode (4448 : NodeIndex) = true := by
  decide +kernel

private theorem node4449 : checkNode (4449 : NodeIndex) = true := by
  decide +kernel

private theorem node4450 : checkNode (4450 : NodeIndex) = true := by
  decide +kernel

private theorem node4451 : checkNode (4451 : NodeIndex) = true := by
  decide +kernel

private theorem node4452 : checkNode (4452 : NodeIndex) = true := by
  decide +kernel

private theorem node4453 : checkNode (4453 : NodeIndex) = true := by
  decide +kernel

private theorem node4454 : checkNode (4454 : NodeIndex) = true := by
  decide +kernel

private theorem node4455 : checkNode (4455 : NodeIndex) = true := by
  decide +kernel

private theorem node4456 : checkNode (4456 : NodeIndex) = true := by
  decide +kernel

private theorem node4457 : checkNode (4457 : NodeIndex) = true := by
  decide +kernel

private theorem node4458 : checkNode (4458 : NodeIndex) = true := by
  decide +kernel

private theorem node4459 : checkNode (4459 : NodeIndex) = true := by
  decide +kernel

private theorem node4460 : checkNode (4460 : NodeIndex) = true := by
  decide +kernel

private theorem node4461 : checkNode (4461 : NodeIndex) = true := by
  decide +kernel

private theorem node4462 : checkNode (4462 : NodeIndex) = true := by
  decide +kernel

private theorem node4463 : checkNode (4463 : NodeIndex) = true := by
  decide +kernel

private theorem node4464 : checkNode (4464 : NodeIndex) = true := by
  decide +kernel

private theorem node4465 : checkNode (4465 : NodeIndex) = true := by
  decide +kernel

private theorem node4466 : checkNode (4466 : NodeIndex) = true := by
  decide +kernel

private theorem node4467 : checkNode (4467 : NodeIndex) = true := by
  decide +kernel

private theorem node4468 : checkNode (4468 : NodeIndex) = true := by
  decide +kernel

private theorem node4469 : checkNode (4469 : NodeIndex) = true := by
  decide +kernel

private theorem node4470 : checkNode (4470 : NodeIndex) = true := by
  decide +kernel

private theorem node4471 : checkNode (4471 : NodeIndex) = true := by
  decide +kernel

private theorem node4472 : checkNode (4472 : NodeIndex) = true := by
  decide +kernel

private theorem node4473 : checkNode (4473 : NodeIndex) = true := by
  decide +kernel

private theorem node4474 : checkNode (4474 : NodeIndex) = true := by
  decide +kernel

private theorem node4475 : checkNode (4475 : NodeIndex) = true := by
  decide +kernel

private theorem node4476 : checkNode (4476 : NodeIndex) = true := by
  decide +kernel

private theorem node4477 : checkNode (4477 : NodeIndex) = true := by
  decide +kernel

private theorem node4478 : checkNode (4478 : NodeIndex) = true := by
  decide +kernel

private theorem node4479 : checkNode (4479 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock139 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4448 + i.val)) = true := by
  fin_cases i
  · exact node4448
  · exact node4449
  · exact node4450
  · exact node4451
  · exact node4452
  · exact node4453
  · exact node4454
  · exact node4455
  · exact node4456
  · exact node4457
  · exact node4458
  · exact node4459
  · exact node4460
  · exact node4461
  · exact node4462
  · exact node4463
  · exact node4464
  · exact node4465
  · exact node4466
  · exact node4467
  · exact node4468
  · exact node4469
  · exact node4470
  · exact node4471
  · exact node4472
  · exact node4473
  · exact node4474
  · exact node4475
  · exact node4476
  · exact node4477
  · exact node4478
  · exact node4479

end Brent.Paper2.JetCertificate
