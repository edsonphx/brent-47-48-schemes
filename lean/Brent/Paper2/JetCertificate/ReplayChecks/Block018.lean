import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [576,608). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node0576 : checkNode (576 : NodeIndex) = true := by
  decide +kernel

private theorem node0577 : checkNode (577 : NodeIndex) = true := by
  decide +kernel

private theorem node0578 : checkNode (578 : NodeIndex) = true := by
  decide +kernel

private theorem node0579 : checkNode (579 : NodeIndex) = true := by
  decide +kernel

private theorem node0580 : checkNode (580 : NodeIndex) = true := by
  decide +kernel

private theorem node0581 : checkNode (581 : NodeIndex) = true := by
  decide +kernel

private theorem node0582 : checkNode (582 : NodeIndex) = true := by
  decide +kernel

private theorem node0583 : checkNode (583 : NodeIndex) = true := by
  decide +kernel

private theorem node0584 : checkNode (584 : NodeIndex) = true := by
  decide +kernel

private theorem node0585 : checkNode (585 : NodeIndex) = true := by
  decide +kernel

private theorem node0586 : checkNode (586 : NodeIndex) = true := by
  decide +kernel

private theorem node0587 : checkNode (587 : NodeIndex) = true := by
  decide +kernel

private theorem node0588 : checkNode (588 : NodeIndex) = true := by
  decide +kernel

private theorem node0589 : checkNode (589 : NodeIndex) = true := by
  decide +kernel

private theorem node0590 : checkNode (590 : NodeIndex) = true := by
  decide +kernel

private theorem node0591 : checkNode (591 : NodeIndex) = true := by
  decide +kernel

private theorem node0592 : checkNode (592 : NodeIndex) = true := by
  decide +kernel

private theorem node0593 : checkNode (593 : NodeIndex) = true := by
  decide +kernel

private theorem node0594 : checkNode (594 : NodeIndex) = true := by
  decide +kernel

private theorem node0595 : checkNode (595 : NodeIndex) = true := by
  decide +kernel

private theorem node0596 : checkNode (596 : NodeIndex) = true := by
  decide +kernel

private theorem node0597 : checkNode (597 : NodeIndex) = true := by
  decide +kernel

private theorem node0598 : checkNode (598 : NodeIndex) = true := by
  decide +kernel

private theorem node0599 : checkNode (599 : NodeIndex) = true := by
  decide +kernel

private theorem node0600 : checkNode (600 : NodeIndex) = true := by
  decide +kernel

private theorem node0601 : checkNode (601 : NodeIndex) = true := by
  decide +kernel

private theorem node0602 : checkNode (602 : NodeIndex) = true := by
  decide +kernel

private theorem node0603 : checkNode (603 : NodeIndex) = true := by
  decide +kernel

private theorem node0604 : checkNode (604 : NodeIndex) = true := by
  decide +kernel

private theorem node0605 : checkNode (605 : NodeIndex) = true := by
  decide +kernel

private theorem node0606 : checkNode (606 : NodeIndex) = true := by
  decide +kernel

private theorem node0607 : checkNode (607 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock018 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (576 + i.val)) = true := by
  fin_cases i
  · exact node0576
  · exact node0577
  · exact node0578
  · exact node0579
  · exact node0580
  · exact node0581
  · exact node0582
  · exact node0583
  · exact node0584
  · exact node0585
  · exact node0586
  · exact node0587
  · exact node0588
  · exact node0589
  · exact node0590
  · exact node0591
  · exact node0592
  · exact node0593
  · exact node0594
  · exact node0595
  · exact node0596
  · exact node0597
  · exact node0598
  · exact node0599
  · exact node0600
  · exact node0601
  · exact node0602
  · exact node0603
  · exact node0604
  · exact node0605
  · exact node0606
  · exact node0607

end Brent.Paper2.JetCertificate
