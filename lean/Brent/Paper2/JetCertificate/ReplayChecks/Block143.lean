import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [4576,4608). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node4576 : checkNode (4576 : NodeIndex) = true := by
  decide +kernel

private theorem node4577 : checkNode (4577 : NodeIndex) = true := by
  decide +kernel

private theorem node4578 : checkNode (4578 : NodeIndex) = true := by
  decide +kernel

private theorem node4579 : checkNode (4579 : NodeIndex) = true := by
  decide +kernel

private theorem node4580 : checkNode (4580 : NodeIndex) = true := by
  decide +kernel

private theorem node4581 : checkNode (4581 : NodeIndex) = true := by
  decide +kernel

private theorem node4582 : checkNode (4582 : NodeIndex) = true := by
  decide +kernel

private theorem node4583 : checkNode (4583 : NodeIndex) = true := by
  decide +kernel

private theorem node4584 : checkNode (4584 : NodeIndex) = true := by
  decide +kernel

private theorem node4585 : checkNode (4585 : NodeIndex) = true := by
  decide +kernel

private theorem node4586 : checkNode (4586 : NodeIndex) = true := by
  decide +kernel

private theorem node4587 : checkNode (4587 : NodeIndex) = true := by
  decide +kernel

private theorem node4588 : checkNode (4588 : NodeIndex) = true := by
  decide +kernel

private theorem node4589 : checkNode (4589 : NodeIndex) = true := by
  decide +kernel

private theorem node4590 : checkNode (4590 : NodeIndex) = true := by
  decide +kernel

private theorem node4591 : checkNode (4591 : NodeIndex) = true := by
  decide +kernel

private theorem node4592 : checkNode (4592 : NodeIndex) = true := by
  decide +kernel

private theorem node4593 : checkNode (4593 : NodeIndex) = true := by
  decide +kernel

private theorem node4594 : checkNode (4594 : NodeIndex) = true := by
  decide +kernel

private theorem node4595 : checkNode (4595 : NodeIndex) = true := by
  decide +kernel

private theorem node4596 : checkNode (4596 : NodeIndex) = true := by
  decide +kernel

private theorem node4597 : checkNode (4597 : NodeIndex) = true := by
  decide +kernel

private theorem node4598 : checkNode (4598 : NodeIndex) = true := by
  decide +kernel

private theorem node4599 : checkNode (4599 : NodeIndex) = true := by
  decide +kernel

private theorem node4600 : checkNode (4600 : NodeIndex) = true := by
  decide +kernel

private theorem node4601 : checkNode (4601 : NodeIndex) = true := by
  decide +kernel

private theorem node4602 : checkNode (4602 : NodeIndex) = true := by
  decide +kernel

private theorem node4603 : checkNode (4603 : NodeIndex) = true := by
  decide +kernel

private theorem node4604 : checkNode (4604 : NodeIndex) = true := by
  decide +kernel

private theorem node4605 : checkNode (4605 : NodeIndex) = true := by
  decide +kernel

private theorem node4606 : checkNode (4606 : NodeIndex) = true := by
  decide +kernel

private theorem node4607 : checkNode (4607 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock143 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (4576 + i.val)) = true := by
  fin_cases i
  · exact node4576
  · exact node4577
  · exact node4578
  · exact node4579
  · exact node4580
  · exact node4581
  · exact node4582
  · exact node4583
  · exact node4584
  · exact node4585
  · exact node4586
  · exact node4587
  · exact node4588
  · exact node4589
  · exact node4590
  · exact node4591
  · exact node4592
  · exact node4593
  · exact node4594
  · exact node4595
  · exact node4596
  · exact node4597
  · exact node4598
  · exact node4599
  · exact node4600
  · exact node4601
  · exact node4602
  · exact node4603
  · exact node4604
  · exact node4605
  · exact node4606
  · exact node4607

end Brent.Paper2.JetCertificate
