import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [448,480). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0448 : checkNode (448 : NodeIndex) = true := by
  decide +kernel

private theorem node0449 : checkNode (449 : NodeIndex) = true := by
  decide +kernel

private theorem node0450 : checkNode (450 : NodeIndex) = true := by
  decide +kernel

private theorem node0451 : checkNode (451 : NodeIndex) = true := by
  decide +kernel

private theorem node0452 : checkNode (452 : NodeIndex) = true := by
  decide +kernel

private theorem node0453 : checkNode (453 : NodeIndex) = true := by
  decide +kernel

private theorem node0454 : checkNode (454 : NodeIndex) = true := by
  decide +kernel

private theorem node0455 : checkNode (455 : NodeIndex) = true := by
  decide +kernel

private theorem node0456 : checkNode (456 : NodeIndex) = true := by
  decide +kernel

private theorem node0457 : checkNode (457 : NodeIndex) = true := by
  decide +kernel

private theorem node0458 : checkNode (458 : NodeIndex) = true := by
  decide +kernel

private theorem node0459 : checkNode (459 : NodeIndex) = true := by
  decide +kernel

private theorem node0460 : checkNode (460 : NodeIndex) = true := by
  decide +kernel

private theorem node0461 : checkNode (461 : NodeIndex) = true := by
  decide +kernel

private theorem node0462 : checkNode (462 : NodeIndex) = true := by
  decide +kernel

private theorem node0463 : checkNode (463 : NodeIndex) = true := by
  decide +kernel

private theorem node0464 : checkNode (464 : NodeIndex) = true := by
  decide +kernel

private theorem node0465 : checkNode (465 : NodeIndex) = true := by
  decide +kernel

private theorem node0466 : checkNode (466 : NodeIndex) = true := by
  decide +kernel

private theorem node0467 : checkNode (467 : NodeIndex) = true := by
  decide +kernel

private theorem node0468 : checkNode (468 : NodeIndex) = true := by
  decide +kernel

private theorem node0469 : checkNode (469 : NodeIndex) = true := by
  decide +kernel

private theorem node0470 : checkNode (470 : NodeIndex) = true := by
  decide +kernel

private theorem node0471 : checkNode (471 : NodeIndex) = true := by
  decide +kernel

private theorem node0472 : checkNode (472 : NodeIndex) = true := by
  decide +kernel

private theorem node0473 : checkNode (473 : NodeIndex) = true := by
  decide +kernel

private theorem node0474 : checkNode (474 : NodeIndex) = true := by
  decide +kernel

private theorem node0475 : checkNode (475 : NodeIndex) = true := by
  decide +kernel

private theorem node0476 : checkNode (476 : NodeIndex) = true := by
  decide +kernel

private theorem node0477 : checkNode (477 : NodeIndex) = true := by
  decide +kernel

private theorem node0478 : checkNode (478 : NodeIndex) = true := by
  decide +kernel

private theorem node0479 : checkNode (479 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock014 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (448 + i.val)) = true := by
  fin_cases i
  · exact node0448
  · exact node0449
  · exact node0450
  · exact node0451
  · exact node0452
  · exact node0453
  · exact node0454
  · exact node0455
  · exact node0456
  · exact node0457
  · exact node0458
  · exact node0459
  · exact node0460
  · exact node0461
  · exact node0462
  · exact node0463
  · exact node0464
  · exact node0465
  · exact node0466
  · exact node0467
  · exact node0468
  · exact node0469
  · exact node0470
  · exact node0471
  · exact node0472
  · exact node0473
  · exact node0474
  · exact node0475
  · exact node0476
  · exact node0477
  · exact node0478
  · exact node0479

end Brent.Paper2.JetCertificate
