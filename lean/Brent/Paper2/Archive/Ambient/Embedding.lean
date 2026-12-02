import Brent.Paper2.Archive.Ambient.Embedding0
import Brent.Paper2.Archive.Ambient.Embedding1
import Brent.Paper2.Archive.Ambient.Embedding2

namespace Brent.Paper2.Archive.AmbientChart
open SparseRat TransportCheck
open scoped AmbientChart

def pivots : Fin 3 → Fin 8 → Fin 16 :=
  ![![15,3,8,10,11,2,1,7],![12,0,5,13,3,7,11,1],![12,7,9,10,11,14,5,2]]
def embDen : Fin 3 → S :=
  ![t 1^2*t 3,t 3^2*t 4*t 5,t 0*t 1*t 4]
def emb : Fin 3 → Fin 16 → Fin 8 → S :=
  ![embedding0,embedding1,embedding2]

theorem pivot_injective : ∀ m, Function.Injective (pivots m) := by decide
theorem embDen_mark : ∀ m, mark (embDen m)≠0 := by decide +kernel
theorem pivot_checks : ∀ m i j,
    eqCheck (emb m (pivots m i) j) (if i=j then embDen m else 0)=true := by decide +kernel

theorem pivot_identity (m : Fin 3) (i j : Fin 8) :
    denote (emb m (pivots m i) j) =
      if i=j then denote (embDen m) else 0 := by
  have h := eq_of_check _ _ (pivot_checks m i j)
  by_cases hij : i=j <;> simpa [hij,show (0 : S)=c 0 from rfl] using h

end Brent.Paper2.Archive.AmbientChart
