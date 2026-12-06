import Brent.Paper2.CoreData.AnchoredTangentData

namespace Brent.Paper2.ActualCore.AnchoredTangent

def sparse0 : List (Fin 352 × Int) := [(9,-4),(10,-4),(26,-4),(27,-4),(48,-2),(49,-2),(50,1),(53,-2),(54,-2),(56,-2),(59,2),(61,2),(62,2),(63,-1),(64,-1),(65,-1),(96,4),(111,2),(115,-2),(116,-1),(119,-2),(120,2),(128,-2),(129,1),(130,-1),(131,1),(136,2),(138,-1),(142,2),(144,-2),(150,-2),(151,1),(152,-1),(153,1),(158,-4),(160,4),(176,4),(181,-4),(199,-2),(204,-1),(208,2),(213,2),(215,2),(216,2),(217,-1),(218,-1),(219,-1),(229,4),(230,-4),(232,4),(242,-4),(294,4),(298,4)]

def v0 (i : Fin 352) : Int :=
  (sparse0.find? (fun p => p.1=i)).map Prod.snd |>.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem annihilates0 : ∀ e : Fin 512, J.mulVec v0 e=0 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
