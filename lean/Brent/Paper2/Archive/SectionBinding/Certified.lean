import Brent.Paper2.Archive.SectionBinding.Check00
import Brent.Paper2.Archive.SectionBinding.Check01
import Brent.Paper2.Archive.SectionBinding.Check02
import Brent.Paper2.Archive.SectionBinding.Check03
import Brent.Paper2.Archive.SectionBinding.Check04
import Brent.Paper2.Archive.SectionBinding.Check05
import Brent.Paper2.Archive.SectionBinding.Check06
import Brent.Paper2.Archive.SectionBinding.Check07
import Brent.Paper2.Archive.SectionBinding.Check08
import Brent.Paper2.Archive.SectionBinding.Check09
import Brent.Paper2.Archive.SectionBinding.Check10
import Brent.Paper2.Archive.SectionBinding.Check11
import Brent.Paper2.Archive.SectionBinding.Check12
import Brent.Paper2.Archive.SectionBinding.Check13
import Brent.Paper2.Archive.SectionBinding.Check14
import Brent.Paper2.Archive.SectionBinding.Check15
import Brent.Paper2.Archive.SectionBinding.Check16
import Brent.Paper2.Archive.SectionBinding.Check17
import Brent.Paper2.Archive.SectionBinding.Check18
import Brent.Paper2.Archive.SectionBinding.Check19
import Brent.Paper2.Archive.SectionBinding.Check20
import Brent.Paper2.Archive.SectionBinding.Check21
import Brent.Paper2.Archive.SectionBinding.Check22
import Brent.Paper2.Archive.SectionBinding.Check23
import Brent.Paper2.Archive.SectionBinding.Check24
import Brent.Paper2.Archive.SectionBinding.Check25
import Brent.Paper2.Archive.SectionBinding.Check26
import Brent.Paper2.Archive.SectionBinding.Check27
import Brent.Paper2.Archive.SectionBinding.Check28
import Brent.Paper2.Archive.SectionBinding.Check29
import Brent.Paper2.Archive.SectionBinding.Check30
import Brent.Paper2.Archive.SectionBinding.Check31

namespace Brent.Paper2.Archive.SectionBinding
open SparseRat TransportCheck
open scoped BigOperators

def idx (b : Fin 32) (i : Fin 16) : Fin 512 := ⟨16*b.val+i.val,by omega⟩

theorem blocks (b : Fin 32) (i : Fin 16) :
    check (error (ActualTransport.decode (idx b i)))=true := by
  fin_cases b
  · exact block00 i
  · exact block01 i
  · exact block02 i
  · exact block03 i
  · exact block04 i
  · exact block05 i
  · exact block06 i
  · exact block07 i
  · exact block08 i
  · exact block09 i
  · exact block10 i
  · exact block11 i
  · exact block12 i
  · exact block13 i
  · exact block14 i
  · exact block15 i
  · exact block16 i
  · exact block17 i
  · exact block18 i
  · exact block19 i
  · exact block20 i
  · exact block21 i
  · exact block22 i
  · exact block23 i
  · exact block24 i
  · exact block25 i
  · exact block26 i
  · exact block27 i
  · exact block28 i
  · exact block29 i
  · exact block30 i
  · exact block31 i

theorem allChecks (e : Equation) : check (error e)=true := by
  let k := ActualTransport.encode e
  let b : Fin 32 := ⟨k.val/16,by have h := k.isLt; omega⟩
  let i : Fin 16 := Fin.ofNat 16 k.val
  have hk : idx b i=k := by
    apply Fin.ext
    simp [idx,b,i,Fin.ofNat]
    omega
  have hh := blocks b i
  rw [hk,ActualTransport.decode_encode] at hh
  exact hh

theorem identity (e : Equation) :
    denote (NormalizedSection.scaledTensor e)*denote (den e)=
      denote NormalizedSection.commonDen*denote (num e) := by
  have h := zero_of_check _ (allChecks e)
  simp only [error_original,NormalizedSection.scaledTensorReplay_eq,
    denote_append,denote_neg,SparsePullback.denote_mulN,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

variable {R : Type*} [CommRing R]

/-- Actual normalized section satisfies the prescribed six-base
target, including at nonreduced coefficient rings with unit chart
denominators. The rational map is represented by its multiplicative
fraction equations. -/
theorem actual_section_solves (E : P 6 →+* R)
    (x : Fin 6 → R) (v : Fin 16 → Fin 3 → Fin 8 → R)
    (hx : ∀ i, E (denote (D i))*x i=E (denote (N i)))
    (hv : ∀ s m i,
      E (denote (NormalizedSection.den (NormalizedSection.factor s m i)))*v s m i=
        E (denote (NormalizedSection.num (NormalizedSection.factor s m i))))
    (hu : ∀ s m i, IsUnit
      (E (denote (NormalizedSection.den (NormalizedSection.factor s m i)))))
    (hc : IsUnit (E (denote NormalizedSection.commonDen)))
    (hD : ∀ i, IsUnit (E (denote (D i))))
    (e : Equation) :
    SparsePullback.evalCoordinates E x (denote (d e))*
      (∑ s : Fin 16, v s 0 e.1*v s 1 e.2.1*v s 2 e.2.2)=
      SparsePullback.evalCoordinates E x (denote (n e)) := by
  classical
  let B := E (denote (SparsePullback.common D (bounds e)))
  have hB : IsUnit B := by
    change IsUnit (E (denote (SparsePullback.prodFin
      (fun i => SparsePullback.power (D i) (bounds e i)))))
    rw [SparsePullback.denote_prodFin,map_prod]
    apply IsUnit.prod
    intro i _
    rw [SparsePullback.denote_power,map_pow]
    exact (hD i).pow _
  have hn := SparsePullback.pullback_eval E x N D (bounds e) (n e) hx (n_bound e)
  have hd := SparsePullback.pullback_eval E x N D (bounds e) (d e) hx (d_bound e)
  have hs := NormalizedSection.section_eval E v hv hu e
  have he := congrArg E (identity e)
  simp only [map_mul] at he
  change E (denote (NormalizedSection.scaledTensor e))*
      E (denote (SparsePullback.pullback N D (bounds e) (d e)))=
      E (denote NormalizedSection.commonDen)*
        E (denote (SparsePullback.pullback N D (bounds e) (n e))) at he
  rw [hs,hd,hn] at he
  apply (hc.mul hB).mul_left_cancel
  calc
    _ = _ := by
      change _ = E (denote NormalizedSection.commonDen)*B*
        SparsePullback.evalCoordinates E x (denote (n e))
      calc
        _ = (E (denote NormalizedSection.commonDen)*
          (∑ s : Fin 16, v s 0 e.1*v s 1 e.2.1*v s 2 e.2.2))*
          (B*SparsePullback.evalCoordinates E x (denote (d e))) := by ring
        _ = E (denote NormalizedSection.commonDen)*
          (B*SparsePullback.evalCoordinates E x (denote (n e))) := he
        _ = _ := by ring

end Brent.Paper2.Archive.SectionBinding
