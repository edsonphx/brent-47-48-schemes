import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1696,1728). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1696 : checkNode (1696 : NodeIndex) = true := by
  decide +kernel

private theorem node1697 : checkNode (1697 : NodeIndex) = true := by
  decide +kernel

private theorem node1698 : checkNode (1698 : NodeIndex) = true := by
  decide +kernel

private theorem node1699 : checkNode (1699 : NodeIndex) = true := by
  decide +kernel

private theorem node1700 : checkNode (1700 : NodeIndex) = true := by
  decide +kernel

private theorem node1701 : checkNode (1701 : NodeIndex) = true := by
  decide +kernel

private theorem node1702 : checkNode (1702 : NodeIndex) = true := by
  decide +kernel

private theorem node1703 : checkNode (1703 : NodeIndex) = true := by
  decide +kernel

private theorem node1704 : checkNode (1704 : NodeIndex) = true := by
  decide +kernel

private theorem node1705 : checkNode (1705 : NodeIndex) = true := by
  decide +kernel

private theorem node1706 : checkNode (1706 : NodeIndex) = true := by
  decide +kernel

private theorem node1707 : checkNode (1707 : NodeIndex) = true := by
  decide +kernel

private theorem node1708 : checkNode (1708 : NodeIndex) = true := by
  decide +kernel

private theorem node1709 : checkNode (1709 : NodeIndex) = true := by
  decide +kernel

private theorem node1710 : checkNode (1710 : NodeIndex) = true := by
  decide +kernel

private theorem node1711 : checkNode (1711 : NodeIndex) = true := by
  decide +kernel

private theorem node1712 : checkNode (1712 : NodeIndex) = true := by
  decide +kernel

private theorem node1713 : checkNode (1713 : NodeIndex) = true := by
  decide +kernel

private theorem node1714 : checkNode (1714 : NodeIndex) = true := by
  decide +kernel

private theorem node1715 : checkNode (1715 : NodeIndex) = true := by
  decide +kernel

private theorem node1716 : checkNode (1716 : NodeIndex) = true := by
  decide +kernel

private theorem node1717 : checkNode (1717 : NodeIndex) = true := by
  decide +kernel

private theorem node1718 : checkNode (1718 : NodeIndex) = true := by
  decide +kernel

private theorem node1719 : checkNode (1719 : NodeIndex) = true := by
  decide +kernel

private theorem node1720 : checkNode (1720 : NodeIndex) = true := by
  decide +kernel

private theorem node1721 : checkNode (1721 : NodeIndex) = true := by
  decide +kernel

private theorem node1722 : checkNode (1722 : NodeIndex) = true := by
  decide +kernel

private theorem node1723 : checkNode (1723 : NodeIndex) = true := by
  decide +kernel

private theorem node1724 : checkNode (1724 : NodeIndex) = true := by
  decide +kernel

private theorem node1725 : checkNode (1725 : NodeIndex) = true := by
  decide +kernel

private theorem node1726 : checkNode (1726 : NodeIndex) = true := by
  decide +kernel

private theorem node1727 : checkNode (1727 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock053 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1696 + i.val)) = true := by
  fin_cases i
  · exact node1696
  · exact node1697
  · exact node1698
  · exact node1699
  · exact node1700
  · exact node1701
  · exact node1702
  · exact node1703
  · exact node1704
  · exact node1705
  · exact node1706
  · exact node1707
  · exact node1708
  · exact node1709
  · exact node1710
  · exact node1711
  · exact node1712
  · exact node1713
  · exact node1714
  · exact node1715
  · exact node1716
  · exact node1717
  · exact node1718
  · exact node1719
  · exact node1720
  · exact node1721
  · exact node1722
  · exact node1723
  · exact node1724
  · exact node1725
  · exact node1726
  · exact node1727

end Brent.Paper2.JetCertificate
