import Brent.Paper2.CoreData.AnchoredTangentData

namespace Brent.Paper2.ActualCore.AnchoredTangent

def sparse2 : List (Fin 352 × Int) := [(22,-2),(28,-1),(31,-2),(38,2),(39,2),(41,-1),(42,-1),(43,1),(44,-4),(45,4),(46,-4),(50,-4),(74,-4),(75,-4),(78,-4),(112,-4),(132,4),(134,-4),(135,4),(154,-2),(156,2),(157,-2),(160,-1),(163,-2),(166,-2),(168,2),(171,2),(172,2),(173,-1),(174,1),(175,-1),(178,-2),(182,-1),(185,-2),(186,-2),(190,2),(193,2),(194,2),(195,-1),(196,1),(197,-1),(202,4),(243,2),(244,-2),(245,2),(248,-1),(251,-2),(252,2),(254,-2),(258,2),(259,2),(261,-1),(262,-1),(263,1),(275,-4),(319,4),(321,-4),(338,-4),(339,4)]

def v2 (i : Fin 352) : Int :=
  (sparse2.find? (fun p => p.1=i)).map Prod.snd |>.getD 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem annihilates2 : ∀ e : Fin 512, J.mulVec v2 e=0 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
