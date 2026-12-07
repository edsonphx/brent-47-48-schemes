import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2496,2528). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2496 : checkNode (2496 : NodeIndex) = true := by
  decide +kernel

private theorem node2497 : checkNode (2497 : NodeIndex) = true := by
  decide +kernel

private theorem node2498 : checkNode (2498 : NodeIndex) = true := by
  decide +kernel

private theorem node2499 : checkNode (2499 : NodeIndex) = true := by
  decide +kernel

private theorem node2500 : checkNode (2500 : NodeIndex) = true := by
  decide +kernel

private theorem node2501 : checkNode (2501 : NodeIndex) = true := by
  decide +kernel

private theorem node2502 : checkNode (2502 : NodeIndex) = true := by
  decide +kernel

private theorem node2503 : checkNode (2503 : NodeIndex) = true := by
  decide +kernel

private theorem node2504 : checkNode (2504 : NodeIndex) = true := by
  decide +kernel

private theorem node2505 : checkNode (2505 : NodeIndex) = true := by
  decide +kernel

private theorem node2506 : checkNode (2506 : NodeIndex) = true := by
  decide +kernel

private theorem node2507 : checkNode (2507 : NodeIndex) = true := by
  decide +kernel

private theorem node2508 : checkNode (2508 : NodeIndex) = true := by
  decide +kernel

private theorem node2509 : checkNode (2509 : NodeIndex) = true := by
  decide +kernel

private theorem node2510 : checkNode (2510 : NodeIndex) = true := by
  decide +kernel

private theorem node2511 : checkNode (2511 : NodeIndex) = true := by
  decide +kernel

private theorem node2512 : checkNode (2512 : NodeIndex) = true := by
  decide +kernel

private theorem node2513 : checkNode (2513 : NodeIndex) = true := by
  decide +kernel

private theorem node2514 : checkNode (2514 : NodeIndex) = true := by
  decide +kernel

private theorem node2515 : checkNode (2515 : NodeIndex) = true := by
  decide +kernel

private theorem node2516 : checkNode (2516 : NodeIndex) = true := by
  decide +kernel

private theorem node2517 : checkNode (2517 : NodeIndex) = true := by
  decide +kernel

private theorem node2518 : checkNode (2518 : NodeIndex) = true := by
  decide +kernel

private theorem node2519 : checkNode (2519 : NodeIndex) = true := by
  decide +kernel

private theorem node2520 : checkNode (2520 : NodeIndex) = true := by
  decide +kernel

private theorem node2521 : checkNode (2521 : NodeIndex) = true := by
  decide +kernel

private theorem node2522 : checkNode (2522 : NodeIndex) = true := by
  decide +kernel

private theorem node2523 : checkNode (2523 : NodeIndex) = true := by
  decide +kernel

private theorem node2524 : checkNode (2524 : NodeIndex) = true := by
  decide +kernel

private theorem node2525 : checkNode (2525 : NodeIndex) = true := by
  decide +kernel

private theorem node2526 : checkNode (2526 : NodeIndex) = true := by
  decide +kernel

private theorem node2527 : checkNode (2527 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock078 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2496 + i.val)) = true := by
  fin_cases i
  · exact node2496
  · exact node2497
  · exact node2498
  · exact node2499
  · exact node2500
  · exact node2501
  · exact node2502
  · exact node2503
  · exact node2504
  · exact node2505
  · exact node2506
  · exact node2507
  · exact node2508
  · exact node2509
  · exact node2510
  · exact node2511
  · exact node2512
  · exact node2513
  · exact node2514
  · exact node2515
  · exact node2516
  · exact node2517
  · exact node2518
  · exact node2519
  · exact node2520
  · exact node2521
  · exact node2522
  · exact node2523
  · exact node2524
  · exact node2525
  · exact node2526
  · exact node2527

end Brent.Paper2.JetCertificate
