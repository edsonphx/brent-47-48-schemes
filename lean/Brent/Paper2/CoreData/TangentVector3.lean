import Brent.Paper2.CoreData.AnchoredTangentData

namespace Brent.Paper2.ActualCore.AnchoredTangent

def sparse3 : List (Fin 352 × Int) := [(0,16),(2,-16),(4,16),(6,8),(30,-16),(66,8),(68,-8),(69,8),(72,8),(77,8),(80,-8),(81,8),(82,-8),(83,-8),(85,4),(86,-4),(87,-4),(89,16),(90,-16),(91,16),(94,-8),(162,16),(165,16),(167,16),(183,-16),(220,-16),(226,-8),(249,16),(253,16),(255,-16),(267,8),(271,-8),(272,8),(277,8),(278,-8),(279,8),(280,-8),(281,-8),(283,4),(284,-4),(285,-4),(288,-16),(292,-8),(308,8),(310,-8),(311,8),(315,8),(316,8),(320,8),(322,-8),(324,8),(327,-4),(328,-4),(329,4),(331,-8),(343,8),(344,-8),(346,8),(349,-4),(350,-4),(351,4)]

def v3 (i : Fin 352) : Int :=
  (sparse3.find? (fun p => p.1=i)).map Prod.snd |>.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem annihilates3 : ∀ e : Fin 512, J.mulVec v3 e=0 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
