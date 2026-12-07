import Brent.Paper2.Archive.Transport.TensorCertified
import Brent.Paper2.Archive.Transport.Coefficient00
import Brent.Paper2.Archive.Transport.Coefficient01
import Brent.Paper2.Archive.Transport.Coefficient02
import Brent.Paper2.Archive.Transport.Coefficient03
import Brent.Paper2.Archive.Transport.Coefficient04
import Brent.Paper2.Archive.Transport.Coefficient05
import Brent.Paper2.Archive.Transport.Coefficient06
import Brent.Paper2.Archive.Transport.Coefficient07
import Brent.Paper2.Archive.Transport.Coefficient08
import Brent.Paper2.Archive.Transport.Coefficient09
import Brent.Paper2.Archive.Transport.Coefficient10

namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck
def coeffIndex (b : Fin 11) (i : Fin 18) : Idx := ⟨18*b.val+i.val,by omega⟩


theorem coefficientBlocks (b : Fin 11) (i : Fin 18) :
    check (coefficientError actual (coeffIndex b i))=true := by
  fin_cases b
  · exact coefficientBlock00 i
  · exact coefficientBlock01 i
  · exact coefficientBlock02 i
  · exact coefficientBlock03 i
  · exact coefficientBlock04 i
  · exact coefficientBlock05 i
  · exact coefficientBlock06 i
  · exact coefficientBlock07 i
  · exact coefficientBlock08 i
  · exact coefficientBlock09 i
  · exact coefficientBlock10 i


theorem coefficientChecks (n : Idx) : check (coefficientError actual n)=true := by
  let b : Fin 11 := ⟨n.val/18,by have h := n.isLt; omega⟩
  let i : Fin 18 := Fin.ofNat 18 n.val
  have h : coeffIndex b i=n := by
    apply Fin.ext
    simp [coeffIndex,b,i,Fin.ofNat]
    omega
  have hh := coefficientBlocks b i
  rw [h] at hh
  exact hh


theorem coefficientBinding (i : Idx) :
    denote actual.commonDen * denote (actual.coefficientNum i) =
      denote (actual.coefficientDen i) * denote (actual.cleared i) :=
  coefficient_identity actual i (coefficientChecks i)

end Brent.Paper2.Archive.ActualTransport
