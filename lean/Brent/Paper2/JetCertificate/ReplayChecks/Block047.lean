import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1504,1536). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1504 : checkNode (1504 : NodeIndex) = true := by
  decide +kernel

private theorem node1505 : checkNode (1505 : NodeIndex) = true := by
  decide +kernel

private theorem node1506 : checkNode (1506 : NodeIndex) = true := by
  decide +kernel

private theorem node1507 : checkNode (1507 : NodeIndex) = true := by
  decide +kernel

private theorem node1508 : checkNode (1508 : NodeIndex) = true := by
  decide +kernel

private theorem node1509 : checkNode (1509 : NodeIndex) = true := by
  decide +kernel

private theorem node1510 : checkNode (1510 : NodeIndex) = true := by
  decide +kernel

private theorem node1511 : checkNode (1511 : NodeIndex) = true := by
  decide +kernel

private theorem node1512 : checkNode (1512 : NodeIndex) = true := by
  decide +kernel

private theorem node1513 : checkNode (1513 : NodeIndex) = true := by
  decide +kernel

private theorem node1514 : checkNode (1514 : NodeIndex) = true := by
  decide +kernel

private theorem node1515 : checkNode (1515 : NodeIndex) = true := by
  decide +kernel

private theorem node1516 : checkNode (1516 : NodeIndex) = true := by
  decide +kernel

private theorem node1517 : checkNode (1517 : NodeIndex) = true := by
  decide +kernel

private theorem node1518 : checkNode (1518 : NodeIndex) = true := by
  decide +kernel

private theorem node1519 : checkNode (1519 : NodeIndex) = true := by
  decide +kernel

private theorem node1520 : checkNode (1520 : NodeIndex) = true := by
  decide +kernel

private theorem node1521 : checkNode (1521 : NodeIndex) = true := by
  decide +kernel

private theorem node1522 : checkNode (1522 : NodeIndex) = true := by
  decide +kernel

private theorem node1523 : checkNode (1523 : NodeIndex) = true := by
  decide +kernel

private theorem node1524 : checkNode (1524 : NodeIndex) = true := by
  decide +kernel

private theorem node1525 : checkNode (1525 : NodeIndex) = true := by
  decide +kernel

private theorem node1526 : checkNode (1526 : NodeIndex) = true := by
  decide +kernel

private theorem node1527 : checkNode (1527 : NodeIndex) = true := by
  decide +kernel

private theorem node1528 : checkNode (1528 : NodeIndex) = true := by
  decide +kernel

private theorem node1529 : checkNode (1529 : NodeIndex) = true := by
  decide +kernel

private theorem node1530 : checkNode (1530 : NodeIndex) = true := by
  decide +kernel

private theorem node1531 : checkNode (1531 : NodeIndex) = true := by
  decide +kernel

private theorem node1532 : checkNode (1532 : NodeIndex) = true := by
  decide +kernel

private theorem node1533 : checkNode (1533 : NodeIndex) = true := by
  decide +kernel

private theorem node1534 : checkNode (1534 : NodeIndex) = true := by
  decide +kernel

private theorem node1535 : checkNode (1535 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock047 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1504 + i.val)) = true := by
  fin_cases i
  · exact node1504
  · exact node1505
  · exact node1506
  · exact node1507
  · exact node1508
  · exact node1509
  · exact node1510
  · exact node1511
  · exact node1512
  · exact node1513
  · exact node1514
  · exact node1515
  · exact node1516
  · exact node1517
  · exact node1518
  · exact node1519
  · exact node1520
  · exact node1521
  · exact node1522
  · exact node1523
  · exact node1524
  · exact node1525
  · exact node1526
  · exact node1527
  · exact node1528
  · exact node1529
  · exact node1530
  · exact node1531
  · exact node1532
  · exact node1533
  · exact node1534
  · exact node1535

end Brent.Paper2.JetCertificate
