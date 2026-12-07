import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [1984,2016). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node1984 : checkNode (1984 : NodeIndex) = true := by
  decide +kernel

private theorem node1985 : checkNode (1985 : NodeIndex) = true := by
  decide +kernel

private theorem node1986 : checkNode (1986 : NodeIndex) = true := by
  decide +kernel

private theorem node1987 : checkNode (1987 : NodeIndex) = true := by
  decide +kernel

private theorem node1988 : checkNode (1988 : NodeIndex) = true := by
  decide +kernel

private theorem node1989 : checkNode (1989 : NodeIndex) = true := by
  decide +kernel

private theorem node1990 : checkNode (1990 : NodeIndex) = true := by
  decide +kernel

private theorem node1991 : checkNode (1991 : NodeIndex) = true := by
  decide +kernel

private theorem node1992 : checkNode (1992 : NodeIndex) = true := by
  decide +kernel

private theorem node1993 : checkNode (1993 : NodeIndex) = true := by
  decide +kernel

private theorem node1994 : checkNode (1994 : NodeIndex) = true := by
  decide +kernel

private theorem node1995 : checkNode (1995 : NodeIndex) = true := by
  decide +kernel

private theorem node1996 : checkNode (1996 : NodeIndex) = true := by
  decide +kernel

private theorem node1997 : checkNode (1997 : NodeIndex) = true := by
  decide +kernel

private theorem node1998 : checkNode (1998 : NodeIndex) = true := by
  decide +kernel

private theorem node1999 : checkNode (1999 : NodeIndex) = true := by
  decide +kernel

private theorem node2000 : checkNode (2000 : NodeIndex) = true := by
  decide +kernel

private theorem node2001 : checkNode (2001 : NodeIndex) = true := by
  decide +kernel

private theorem node2002 : checkNode (2002 : NodeIndex) = true := by
  decide +kernel

private theorem node2003 : checkNode (2003 : NodeIndex) = true := by
  decide +kernel

private theorem node2004 : checkNode (2004 : NodeIndex) = true := by
  decide +kernel

private theorem node2005 : checkNode (2005 : NodeIndex) = true := by
  decide +kernel

private theorem node2006 : checkNode (2006 : NodeIndex) = true := by
  decide +kernel

private theorem node2007 : checkNode (2007 : NodeIndex) = true := by
  decide +kernel

private theorem node2008 : checkNode (2008 : NodeIndex) = true := by
  decide +kernel

private theorem node2009 : checkNode (2009 : NodeIndex) = true := by
  decide +kernel

private theorem node2010 : checkNode (2010 : NodeIndex) = true := by
  decide +kernel

private theorem node2011 : checkNode (2011 : NodeIndex) = true := by
  decide +kernel

private theorem node2012 : checkNode (2012 : NodeIndex) = true := by
  decide +kernel

private theorem node2013 : checkNode (2013 : NodeIndex) = true := by
  decide +kernel

private theorem node2014 : checkNode (2014 : NodeIndex) = true := by
  decide +kernel

private theorem node2015 : checkNode (2015 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock062 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (1984 + i.val)) = true := by
  fin_cases i
  · exact node1984
  · exact node1985
  · exact node1986
  · exact node1987
  · exact node1988
  · exact node1989
  · exact node1990
  · exact node1991
  · exact node1992
  · exact node1993
  · exact node1994
  · exact node1995
  · exact node1996
  · exact node1997
  · exact node1998
  · exact node1999
  · exact node2000
  · exact node2001
  · exact node2002
  · exact node2003
  · exact node2004
  · exact node2005
  · exact node2006
  · exact node2007
  · exact node2008
  · exact node2009
  · exact node2010
  · exact node2011
  · exact node2012
  · exact node2013
  · exact node2014
  · exact node2015

end Brent.Paper2.JetCertificate
