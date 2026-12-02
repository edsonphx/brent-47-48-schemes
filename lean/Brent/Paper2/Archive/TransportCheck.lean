import Brent.Paper2.Archive.SparseRat
import Mathlib.Tactic.SplitIfs

/-! The concrete 512 sixth-line identities are generated from the
archive. This checker binds the scaled tensor and coefficient
numerators to their original fractions, rather than accepting a
recorded list of polynomial zeros. -/
namespace Brent.Paper2.Archive.TransportCheck
open SparseRat
open scoped BigOperators

abbrev Poly := Sparse 6
abbrev Equation := Fin 8 × Fin 8 × Fin 8
abbrev Idx := Fin 198

structure Data where
  scale : Poly
  commonDen : Poly
  tensorNum : Equation → Poly
  tensorDen : Equation → Poly
  scaled : Equation → Poly
  coefficientNum : Idx → Poly
  coefficientDen : Idx → Poly
  cleared : Idx → Poly

def replaceMode (e : Equation) (m : Fin 3) (j : Fin 8) : Equation :=
  if m=0 then (j,e.2.1,e.2.2)
  else if m=1 then (e.1,j,e.2.2) else (e.1,e.2.1,j)

def modeCoord (e : Equation) (m : Fin 3) : Fin 8 :=
  if m=0 then e.1 else if m=1 then e.2.1 else e.2.2

def modeIdx (e : Equation) (m : Fin 3) (j : Fin 8) : Idx :=
  ⟨64*m.val+8*(modeCoord e m).val+j.val,by
    have hm := m.isLt
    have hi := (modeCoord e m).isLt
    have hj := j.isLt
    omega⟩

def baseIdx (i : Fin 6) : Idx := ⟨192+i.val,by omega⟩

def tensorError (d : Data) (e : Equation) : Poly :=
  mul d.scale (d.tensorNum e)++neg (mul (d.tensorDen e) (d.scaled e))

def coefficientError (d : Data) (i : Idx) : Poly :=
  mul d.commonDen (d.coefficientNum i)++neg (mul (d.coefficientDen i) (d.cleared i))

def transportError (d : Data) (e : Equation) : Poly :=
  mul d.commonDen (derivative 2 (d.scaled e))++
  neg (sumFin fun m : Fin 3 =>
    sumFin fun j : Fin 8 => mul (d.cleared (modeIdx e m j)) (d.scaled (replaceMode e m j)))++
  neg (sumFin fun i : Fin 6 =>
    if i=2 then [] else mul (d.cleared (baseIdx i)) (derivative i (d.scaled e)))

theorem tensor_identity (d : Data) (e : Equation)
    (h : check (tensorError d e)=true) :
    denote d.scale*denote (d.tensorNum e)=denote (d.tensorDen e)*denote (d.scaled e) := by
  have h' := zero_of_check _ h
  simp only [tensorError,denote_append,denote_neg,denote_mul,← sub_eq_add_neg] at h'
  exact sub_eq_zero.mp h'

theorem coefficient_identity (d : Data) (i : Idx)
    (h : check (coefficientError d i)=true) :
    denote d.commonDen*denote (d.coefficientNum i)=
      denote (d.coefficientDen i)*denote (d.cleared i) := by
  have h' := zero_of_check _ h
  simp only [coefficientError,denote_append,denote_neg,denote_mul,← sub_eq_add_neg] at h'
  exact sub_eq_zero.mp h'

theorem transport_identity (d : Data) (e : Equation)
    (h : check (transportError d e)=true) :
    denote d.commonDen*MvPolynomial.pderiv 2 (denote (d.scaled e))=
      (∑ m : Fin 3, ∑ j : Fin 8,
        denote (d.cleared (modeIdx e m j))*denote (d.scaled (replaceMode e m j)))+
      ∑ i : Fin 6, if i=2 then 0 else
        denote (d.cleared (baseIdx i))*MvPolynomial.pderiv i (denote (d.scaled e)) := by
  have h' := zero_of_check _ h
  simp only [transportError,denote_append,denote_neg,denote_mul,denote_derivative,
    denote_sumFin] at h'
  have hsum : (∑ i : Fin 6, denote (if i=2 then [] else
      mul (d.cleared (baseIdx i)) (derivative i (d.scaled e))))=
      ∑ i : Fin 6, if i=2 then 0 else
        denote (d.cleared (baseIdx i))*MvPolynomial.pderiv i (denote (d.scaled e)) := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [hsum] at h'
  apply sub_eq_zero.mp
  calc
    _ = _ := by abel
    _ = 0 := h'

end Brent.Paper2.Archive.TransportCheck
