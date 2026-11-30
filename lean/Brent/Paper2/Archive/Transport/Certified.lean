import Brent.Paper2.Archive.Transport.Check00
import Brent.Paper2.Archive.Transport.Check01
import Brent.Paper2.Archive.Transport.Check02
import Brent.Paper2.Archive.Transport.Check03
import Brent.Paper2.Archive.Transport.Check04
import Brent.Paper2.Archive.Transport.Check05
import Brent.Paper2.Archive.Transport.Check06
import Brent.Paper2.Archive.Transport.Check07
import Brent.Paper2.Archive.Transport.Check08
import Brent.Paper2.Archive.Transport.Check09
import Brent.Paper2.Archive.Transport.Check10
import Brent.Paper2.Archive.Transport.Check11
import Brent.Paper2.Archive.Transport.Check12
import Brent.Paper2.Archive.Transport.Check13
import Brent.Paper2.Archive.Transport.Check14
import Brent.Paper2.Archive.Transport.Check15
import Brent.Paper2.Archive.Transport.Check16
import Brent.Paper2.Archive.Transport.Check17
import Brent.Paper2.Archive.Transport.Check18
import Brent.Paper2.Archive.Transport.Check19
import Brent.Paper2.Archive.Transport.Check20
import Brent.Paper2.Archive.Transport.Check21
import Brent.Paper2.Archive.Transport.Check22
import Brent.Paper2.Archive.Transport.Check23
import Brent.Paper2.Archive.Transport.Check24
import Brent.Paper2.Archive.Transport.Check25
import Brent.Paper2.Archive.Transport.Check26
import Brent.Paper2.Archive.Transport.Check27
import Brent.Paper2.Archive.Transport.Check28
import Brent.Paper2.Archive.Transport.Check29
import Brent.Paper2.Archive.Transport.Check30
import Brent.Paper2.Archive.Transport.Check31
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
def blockIndex (b : Fin 32) (i : Fin 16) : Fin 512 := ⟨16*b.val+i.val,by omega⟩
def coeffIndex (b : Fin 11) (i : Fin 18) : Idx := ⟨18*b.val+i.val,by omega⟩

theorem tensorBlocks (b : Fin 32) (i : Fin 16) :
    check (tensorError actual (decode (blockIndex b i)))=true := by
  fin_cases b
  · exact tensorBlock00 i
  · exact tensorBlock01 i
  · exact tensorBlock02 i
  · exact tensorBlock03 i
  · exact tensorBlock04 i
  · exact tensorBlock05 i
  · exact tensorBlock06 i
  · exact tensorBlock07 i
  · exact tensorBlock08 i
  · exact tensorBlock09 i
  · exact tensorBlock10 i
  · exact tensorBlock11 i
  · exact tensorBlock12 i
  · exact tensorBlock13 i
  · exact tensorBlock14 i
  · exact tensorBlock15 i
  · exact tensorBlock16 i
  · exact tensorBlock17 i
  · exact tensorBlock18 i
  · exact tensorBlock19 i
  · exact tensorBlock20 i
  · exact tensorBlock21 i
  · exact tensorBlock22 i
  · exact tensorBlock23 i
  · exact tensorBlock24 i
  · exact tensorBlock25 i
  · exact tensorBlock26 i
  · exact tensorBlock27 i
  · exact tensorBlock28 i
  · exact tensorBlock29 i
  · exact tensorBlock30 i
  · exact tensorBlock31 i

theorem tensorChecks (e : Equation) : check (tensorError actual e)=true := by
  let n := encode e
  let b : Fin 32 := ⟨n.val/16,by have h := n.isLt; omega⟩
  let i : Fin 16 := Fin.ofNat 16 n.val
  have h : blockIndex b i=n := by
    apply Fin.ext
    simp [blockIndex,b,i,Fin.ofNat]
    omega
  have hh := tensorBlocks b i
  rw [h,decode_encode] at hh
  exact hh


theorem transportBlocks (b : Fin 32) (i : Fin 16) :
    check (transportError actual (decode (blockIndex b i)))=true := by
  fin_cases b
  · exact transportBlock00 i
  · exact transportBlock01 i
  · exact transportBlock02 i
  · exact transportBlock03 i
  · exact transportBlock04 i
  · exact transportBlock05 i
  · exact transportBlock06 i
  · exact transportBlock07 i
  · exact transportBlock08 i
  · exact transportBlock09 i
  · exact transportBlock10 i
  · exact transportBlock11 i
  · exact transportBlock12 i
  · exact transportBlock13 i
  · exact transportBlock14 i
  · exact transportBlock15 i
  · exact transportBlock16 i
  · exact transportBlock17 i
  · exact transportBlock18 i
  · exact transportBlock19 i
  · exact transportBlock20 i
  · exact transportBlock21 i
  · exact transportBlock22 i
  · exact transportBlock23 i
  · exact transportBlock24 i
  · exact transportBlock25 i
  · exact transportBlock26 i
  · exact transportBlock27 i
  · exact transportBlock28 i
  · exact transportBlock29 i
  · exact transportBlock30 i
  · exact transportBlock31 i

theorem transportChecks (e : Equation) : check (transportError actual e)=true := by
  let n := encode e
  let b : Fin 32 := ⟨n.val/16,by have h := n.isLt; omega⟩
  let i : Fin 16 := Fin.ofNat 16 n.val
  have h : blockIndex b i=n := by
    apply Fin.ext
    simp [blockIndex,b,i,Fin.ofNat]
    omega
  have hh := transportBlocks b i
  rw [h,decode_encode] at hh
  exact hh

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

theorem tensorBinding (e : Equation) := tensor_identity actual e (tensorChecks e)
theorem coefficientBinding (i : Idx) := coefficient_identity actual i (coefficientChecks i)
theorem allTransport (e : Equation) := transport_identity actual e (transportChecks e)

end Brent.Paper2.Archive.ActualTransport
