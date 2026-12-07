import Brent.Paper2.CoreData.AnchoredTangentData

namespace Brent.Paper2.ActualCore.AnchoredTangent

def sparse1 : List (Fin 352 × Int) := [(1,-4),(5,4),(7,-4),(11,-4),(13,-4),(14,4),(15,-4),(18,-4),(19,2),(20,2),(21,2),(51,8),(52,-8),(57,-8),(67,-8),(72,-4),(92,4),(93,4),(95,-4),(99,-4),(101,4),(103,4),(104,-4),(107,2),(108,-2),(109,-2),(117,8),(118,8),(121,8),(145,8),(209,8),(221,4),(227,4),(235,4),(236,-4),(239,2),(240,-2),(241,-2),(268,8),(269,8),(270,-4),(290,-4),(292,4),(293,-4),(300,4),(301,-4),(304,-4),(305,2),(306,2),(307,2),(309,-8),(313,8),(314,4),(334,-8),(336,4)]

def v1 (i : Fin 352) : Int :=
  (sparse1.find? (fun p => p.1=i)).map Prod.snd |>.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem annihilates1 : ∀ e : Fin 512, J.mulVec v1 e=0 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
