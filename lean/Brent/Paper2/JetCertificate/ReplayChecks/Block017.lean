import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [544,576). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0544 : checkNode (544 : NodeIndex) = true := by
  decide +kernel

private theorem node0545 : checkNode (545 : NodeIndex) = true := by
  decide +kernel

private theorem node0546 : checkNode (546 : NodeIndex) = true := by
  decide +kernel

private theorem node0547 : checkNode (547 : NodeIndex) = true := by
  decide +kernel

private theorem node0548 : checkNode (548 : NodeIndex) = true := by
  decide +kernel

private theorem node0549 : checkNode (549 : NodeIndex) = true := by
  decide +kernel

private theorem node0550 : checkNode (550 : NodeIndex) = true := by
  decide +kernel

private theorem node0551 : checkNode (551 : NodeIndex) = true := by
  decide +kernel

private theorem node0552 : checkNode (552 : NodeIndex) = true := by
  decide +kernel

private theorem node0553 : checkNode (553 : NodeIndex) = true := by
  decide +kernel

private theorem node0554 : checkNode (554 : NodeIndex) = true := by
  decide +kernel

private theorem node0555 : checkNode (555 : NodeIndex) = true := by
  decide +kernel

private theorem node0556 : checkNode (556 : NodeIndex) = true := by
  decide +kernel

private theorem node0557 : checkNode (557 : NodeIndex) = true := by
  decide +kernel

private theorem node0558 : checkNode (558 : NodeIndex) = true := by
  decide +kernel

private theorem node0559 : checkNode (559 : NodeIndex) = true := by
  decide +kernel

private theorem node0560 : checkNode (560 : NodeIndex) = true := by
  decide +kernel

private theorem node0561 : checkNode (561 : NodeIndex) = true := by
  decide +kernel

private theorem node0562 : checkNode (562 : NodeIndex) = true := by
  decide +kernel

private theorem node0563 : checkNode (563 : NodeIndex) = true := by
  decide +kernel

private theorem node0564 : checkNode (564 : NodeIndex) = true := by
  decide +kernel

private theorem node0565 : checkNode (565 : NodeIndex) = true := by
  decide +kernel

private theorem node0566 : checkNode (566 : NodeIndex) = true := by
  decide +kernel

private theorem node0567 : checkNode (567 : NodeIndex) = true := by
  decide +kernel

private theorem node0568 : checkNode (568 : NodeIndex) = true := by
  decide +kernel

private theorem node0569 : checkNode (569 : NodeIndex) = true := by
  decide +kernel

private theorem node0570 : checkNode (570 : NodeIndex) = true := by
  decide +kernel

private theorem node0571 : checkNode (571 : NodeIndex) = true := by
  decide +kernel

private theorem node0572 : checkNode (572 : NodeIndex) = true := by
  decide +kernel

private theorem node0573 : checkNode (573 : NodeIndex) = true := by
  decide +kernel

private theorem node0574 : checkNode (574 : NodeIndex) = true := by
  decide +kernel

private theorem node0575 : checkNode (575 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock017 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (544 + i.val)) = true := by
  fin_cases i
  · exact node0544
  · exact node0545
  · exact node0546
  · exact node0547
  · exact node0548
  · exact node0549
  · exact node0550
  · exact node0551
  · exact node0552
  · exact node0553
  · exact node0554
  · exact node0555
  · exact node0556
  · exact node0557
  · exact node0558
  · exact node0559
  · exact node0560
  · exact node0561
  · exact node0562
  · exact node0563
  · exact node0564
  · exact node0565
  · exact node0566
  · exact node0567
  · exact node0568
  · exact node0569
  · exact node0570
  · exact node0571
  · exact node0572
  · exact node0573
  · exact node0574
  · exact node0575

end Brent.Paper2.JetCertificate
