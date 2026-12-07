import Brent.Paper2.Nonlinear.OddRankElimination
import Brent.Paper2.Nonlinear.OddInteriorPhysical
import Brent.Paper2.Nonlinear.ActualGenericCrossClosure

/-! Exact binding of the physical seven-coefficient remainder to the
104 interior polynomial row templates of the final (not first-jet)
odd operator. No finite-point vanishing is used. -/
namespace Brent.Paper2.Nonlinear.OddClosure
open scoped BigOperators
open Receiving PhysicalSource
open Receiving.ActualCrossReduction Receiving.ActualCrossQuotient
open OddRankSource (K base firstRoot secondRoot)
open OddRankActual (physical)
open OrderedCoverPhysicalUnits
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

namespace Packing
open Receiving.FinalRemainder (coefficient packed)
open Receiving.OddInterior (oddMatrix actualVector pack chartIndex monIndex grade entry)

theorem matrices_same {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (b : GraphBase L) (v : Input L) (l m : L) (ch : Fin 2) (k : Fin 7) :
    coefficient b v l m ch k=oddMatrix b v l m ch k := by
  fin_cases ch <;> rfl

/-- The two physical packings use exactly the same common c²d pivot,
chart index, parity block, and row-major matrix entry. -/
theorem vectors_same {L : Type*} [Field L] [CharZero L] [DecidableEq L]
    (b : GraphBase L) (v : Input L) (l m : L) :
    packed b v l m=actualVector b v l m := by
  funext t
  have hr : Fin.ofNat 4 ((Fin.ofNat 16 t.val).val/4)=
      Fin.ofNat 4 (t.val/4) := by
    apply Fin.ext
    simp [Fin.val_ofNat] <;> omega
  have hc : Fin.ofNat 4 ((Fin.ofNat 16 t.val).val)=Fin.ofNat 4 t.val := by
    apply Fin.ext
    simp [Fin.val_ofNat] <;> omega
  have hp (g : Fin 2) (i : Fin 4) :
      Receiving.OddJetCoefficients.physIndex g i=
        Fin.ofNat 8 (4*g.val+i.val) := by
    apply Fin.ext
    have hg := g.isLt
    have hi := i.isLt
    simp [Receiving.OddJetCoefficients.physIndex,Fin.val_ofNat] <;> omega
  simp only [packed,actualVector,pack,chartIndex,monIndex,grade,entry,
    CrossProjectorBinding.vec,CrossPolynomialOperator.block,hr,hc,hp,matrices_same]
end Packing

def vector : Fin 448 → K :=
  Receiving.FinalRemainder.packed base
    (OrderedCoverPhysicalUnits.orderedInput 0 0) firstRoot secondRoot

theorem vector_is_marked :
    MarkedDescentChart.OddZeros ↔ vector=0 := Iff.rfl

/-- The final odd operator's natural-number trace indices are only
used in the ranges 0..1 and 0..3. Within those ranges they agree
with the Fin-indexed physical interior operator. -/
theorem sample_row_binding {L : Type*} [CommRing L]
    (a : OddRankPolynomial.Data L) (b : CrossPolynomialOperator.Data L)
    (hl : a.left=b.left) (hm : a.right=b.right)
    (c d : L) (i : Fin 104) (j : Fin 448) :
    OddRulingCoefficient.pointRow (OddRankPolynomial.sample a c d) i j =
      OddJetCoefficient.pointRow (Receiving.OddInterior.genericSample b c d) i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hg : (Fin.ofNat 2 (j.val/224) : Fin 2).val=j.val/224 := by
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt (show j.val/224<2 by omega)]
  have hch : (Fin.ofNat 2 ((i.val-96)/4) : Fin 2)=0 ↔
      (i.val-96)/4=0 := by
    rw [Fin.ext_iff]
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt (show (i.val-96)/4<2 by omega)]
  have hp : (Fin.ofNat 4 (i.val-96) : Fin 4).val=(i.val-96)%4 := by
    simp [Fin.val_ofNat]
  simp [OddRulingCoefficient.pointRow,OddJetCoefficient.pointRow,
    OddRankPolynomial.sample,OddRankPolynomial.comm,
    Receiving.OddInterior.genericSample,
    Receiving.OddInterior.interiorSample,Receiving.OddInterior.comm16,
    hl,hm,hg,hch,hp]

theorem polynomial_row_binding (i : Fin 296) (hi : i.val<104) (j : Fin 448) :
    OddRankPolynomial.polyRow physical i j =
      Receiving.OddInterior.polyInterior
        (CrossPolynomialOperator.physicalData base firstRoot secondRoot) ⟨i.val,hi⟩ j := by
  have hidx : Fin.ofNat 104 i.val=(⟨i.val,hi⟩ : Fin 104) := by
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt hi]
  unfold OddRankPolynomial.polyRow OddRankPolynomial.row
    Receiving.OddInterior.polyInterior
  rw [if_pos hi,hidx]
  apply sample_row_binding <;> rfl

theorem polynomial_equation_binding (i : Fin 296) (hi : i.val<104) :
    OddRankPolynomial.polyEquation physical i =
      cubicPoly K (Receiving.ActualCubic.chartCoeff base firstRoot secondRoot) := by
  rw [← Receiving.ActualGenericCrossRows.polyCubic_binding
    (OrderedCoverPhysicalUnits.actual_openChart 0 0)]
  unfold OddRankPolynomial.polyEquation OddRankPolynomial.equation
  rw [if_pos hi]
  rfl

/-- Every generic interior row is now a divisibility for the single
marked physical vector, assuming only the independent cross closure.
There is no odd-vanishing or generic-rank premise here. -/
theorem interior_rows (hx : MarkedDescentChart.CrossZeros)
    (i : Fin 296) (hi : i.val<104) :
    OddRankPolynomial.polyEquation physical i ∣
      ∑ j : Fin 448, vector j • OddRankPolynomial.polyRow physical i j := by
  have hL (h : Fin 2) :
      leftMatrix base (OrderedCoverPhysicalUnits.orderedInput 0 0) firstRoot secondRoot h=0 := by
    funext k
    exact hx.1 h k
  have hR (h : Fin 2) :
      rightMatrix base (OrderedCoverPhysicalUnits.orderedInput 0 0) firstRoot secondRoot h=0 := by
    funext k
    exact hx.2 h k
  have hv : vector=Receiving.OddInterior.actualVector base
      (OrderedCoverPhysicalUnits.orderedInput 0 0) firstRoot secondRoot :=
    Packing.vectors_same _ _ _ _
  simp only [polynomial_equation_binding i hi,polynomial_row_binding i hi,hv]
  exact Receiving.OddInterior.interior_divisibility
    (OrderedCoverPhysicalUnits.actual_openChart 0 0)
    OrderedCoverPhysicalUnits.actual_ccd_nonzero
    (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0) hL hR ⟨i.val,hi⟩

end
end Brent.Paper2.Nonlinear.OddClosure
