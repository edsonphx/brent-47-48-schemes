import Brent.Paper2.SpectralCompatibility.FullFieldCompatibility

/-! The original full-field commutator numerators are exact multiples
of the actual determinant cubic. The equalities below hold before
imposing the cubic equation, including on rings with nilpotents.
No new coefficient evaluation or rank certificate is required. -/
namespace Brent.Paper2.SpectralCompatibility.CubicIdealIdentity

open Nonlinear Nonlinear.Receiving
open Nonlinear.MarkedDescentChart (gv generic_open)
open Nonlinear.RankSource (base firstRoot secondRoot)
open Nonlinear.Receiving.ActualCubic (chartCoeff)
open Nonlinear.Receiving.ActualNumerators
open Nonlinear.Receiving.ActualCrossReduction
open Nonlinear.Receiving.ActualCrossQuotient
open scoped BigOperators

noncomputable section

abbrev K := Nonlinear.RankSource.K
local instance : DecidableEq K := Classical.decEq _

abbrev cubic : CubicReduction.Coeff K :=
  chartCoeff base firstRoot secondRoot

def leftNumerator (h : Fin 2) (i j : Fin 8) : CubicReduction.Coeff K :=
  crossCoeff (EtaArchive.actualSource base) gv firstRoot secondRoot h i j

def rightNumerator (h : Fin 2) (i j : Fin 8) : CubicReduction.Coeff K :=
  RightChartNumeratorTransport.rightCross
    (EtaArchive.actualSource base) gv firstRoot secondRoot h i j

def oddNumerator (ch : Fin 2) (i j : Fin 8) : CubicReduction.Coeff K :=
  FinalRemainder.unreduced base gv firstRoot secondRoot ch i j

/-- The unique common-pivot coefficient of the cubic multiple. -/
def multiplier (n : CubicReduction.Coeff K) : K := n.ccd / cubic.ccd

theorem pivot_nonzero : cubic.ccd ≠ 0 :=
  OrderedCoverPhysicalUnits.actual_ccd_nonzero

private theorem exact_multiple {A : Type*} [CommRing A]
    (f : K →+* A) (n : CubicReduction.Coeff K) (x y : A)
    (hz : CubicReduction.eval
      (CubicReduction.mapCoeff f (CubicReduction.reduce n cubic)) x y = 0) :
    CubicReduction.eval (CubicReduction.mapCoeff f n) x y =
      f (multiplier n) * CubicReduction.eval
        (CubicReduction.mapCoeff f cubic) x y := by
  calc
    _ = f (multiplier n) *
        CubicReduction.eval (CubicReduction.mapCoeff f cubic) x y +
        CubicReduction.eval
          (CubicReduction.mapCoeff f (CubicReduction.reduce n cubic)) x y := by
      simp only [multiplier, CubicReduction.reduce, CubicReduction.map_reduction]
      exact CubicReduction.exact_reduction _ _ _ _ _
    _ = _ := by rw [hz, add_zero]

/-- Every entry of both left cross families, with the exact multiplier
from the original nine coefficients and no cubic-vanishing assumption. -/
theorem left_multiple {A : Type*} [CommRing A]
    (f : K →+* A) (h : Fin 2) (i j : Fin 8) (x y : A) :
    CubicReduction.eval (CubicReduction.mapCoeff f (leftNumerator h i j)) x y =
      f (multiplier (leftNumerator h i j)) *
        CubicReduction.eval (CubicReduction.mapCoeff f cubic) x y := by
  apply exact_multiple
  change CubicReduction.eval (CubicReduction.mapCoeff f
    (leftReduced base gv firstRoot secondRoot h i j)) x y = 0
  rw [mapped_five f _ (left_five generic_open pivot_nonzero h i j)]
  have hc := (FullFieldCompatibility.full_generic_coefficients 0).1
  have hz (k : Fin 5) :
      fiveVector (leftReduced base gv firstRoot secondRoot h i j) k = 0 :=
    congrArg (fun M : Mat8 K => M i j) (hc.1 h k)
  simp [hz]

/-- Same cubic and same pivot, without silently interchanging the two
ruling coordinates when reconstructing the right cross families. -/
theorem right_multiple {A : Type*} [CommRing A]
    (f : K →+* A) (h : Fin 2) (i j : Fin 8) (x y : A) :
    CubicReduction.eval (CubicReduction.mapCoeff f (rightNumerator h i j)) x y =
      f (multiplier (rightNumerator h i j)) *
        CubicReduction.eval (CubicReduction.mapCoeff f cubic) x y := by
  apply exact_multiple
  change CubicReduction.eval (CubicReduction.mapCoeff f
    (rightReduced base gv firstRoot secondRoot h i j)) x y = 0
  rw [mapped_five f _ (right_five generic_open pivot_nonzero h i j)]
  have hc := (FullFieldCompatibility.full_generic_coefficients 0).1
  have hz (k : Fin 5) :
      fiveVector (rightReduced base gv firstRoot secondRoot h i j) k = 0 :=
    congrArg (fun M : Mat8 K => M i j) (hc.2 h k)
  simp [hz]

/-- Both odd reference charts: unpack all 448 coefficients into full
8-by-8 matrices, including the structural complementary zero blocks. -/
theorem odd_multiple {A : Type*} [CommRing A]
    (f : K →+* A) (ch : Fin 2) (i j : Fin 8) (x y : A) :
    CubicReduction.eval (CubicReduction.mapCoeff f (oddNumerator ch i j)) x y =
      f (multiplier (oddNumerator ch i j)) *
        CubicReduction.eval (CubicReduction.mapCoeff f cubic) x y := by
  apply exact_multiple
  change CubicReduction.eval (CubicReduction.mapCoeff f
    (FinalRemainder.reduced base gv firstRoot secondRoot ch i j)) x y = 0
  rw [FinalRemainder.mapped_basis f generic_open pivot_nonzero ch i j x y]
  have ho := (FullFieldCompatibility.full_generic_coefficients 0).2
  have hz (k : Fin 7) :
      FinalRemainder.coefficient base gv firstRoot secondRoot ch k i j = 0 :=
    congrArg (fun M : Mat8 K => M i j) (FinalRemainder.packed_zero generic_open ho ch k)
  simp [hz]

section MatrixIdentities

variable {A : Type*} [CommRing A]
variable (f : K →+* A) (x y : A)

def Hleft : Mat8 A := liftAffine f (evenAffine base firstRoot false) x y
def Hright : Mat8 A := liftAffine f (evenAffine base secondRoot true) x y
def Jleft : Mat8 A := liftAffine f (inverseAffine base firstRoot false) x y
def Jright : Mat8 A := liftAffine f (inverseAffine base secondRoot true) x y
def oddSlice (h : Fin 2) : Mat8 A :=
  liftAffine f (oddAffine (EtaArchive.actualSource base) gv firstRoot secondRoot h) x y

def oddReference (ch : Fin 2) : Mat8 A :=
  liftAffine f (FinalRemainder.inverseSlots base firstRoot secondRoot ch) x y

/-- The constant coefficient is the original boundary identity;
the other nine coefficients give the exact cubic multiple. -/
theorem left_entry (h : Fin 2) (i j : Fin 8) :
    CommutatorIdentities.cross (Hright f x y) (Jleft f x y)
      (oddSlice f x y h) i j =
      f (multiplier (leftNumerator h i j)) *
        CubicReduction.eval (CubicReduction.mapCoeff f cubic) x y := by
  have h0 := SourceReceiverBaseline.constant_cross base generic_open.graph.physical
    generic_open.donor (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0)
    firstRoot secondRoot generic_open.refL (oddIndex h)
  unfold Hright Jleft oddSlice
  rw [lift_comm _ _ _ _ x y h0 i j]
  exact left_multiple f h i j x y

theorem right_entry (h : Fin 2) (i j : Fin 8) :
    CommutatorIdentities.cross (Hleft f x y) (Jright f x y)
      (oddSlice f x y h) i j =
      f (multiplier (rightNumerator h i j)) *
        CubicReduction.eval (CubicReduction.mapCoeff f cubic) x y := by
  have h0 := SourceReceiverBaseline.constant_cross base generic_open.graph.physical
    generic_open.donor (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0)
    secondRoot firstRoot generic_open.refR (oddIndex h)
  unfold Hleft Jright oddSlice
  rw [lift_comm _ _ _ _ x y h0 i j]
  exact right_multiple f h i j x y

theorem odd_entry (ch : Fin 2) (i j : Fin 8) :
    CommutatorIdentities.odd (oddSlice f x y 0) (oddSlice f x y 1)
      (oddReference f x y ch) i j =
      f (multiplier (oddNumerator ch i j)) *
        CubicReduction.eval (CubicReduction.mapCoeff f cubic) x y := by
  let U := oddAffine (EtaArchive.actualSource base) gv firstRoot secondRoot 0
  let V := oddAffine (EtaArchive.actualSource base) gv firstRoot secondRoot 1
  let J := FinalRemainder.inverseSlots base firstRoot secondRoot ch
  have hR := OrderedCoverPhysicalUnits.receiver_reference 0
  have hO := OrderedCoverPhysicalUnits.omega_nonzero 0
  have h0 : U 0 * J 0 * V 0 = V 0 * J 0 * U 0 := by
    fin_cases ch
    · exact SourceReceiverBaseline.constant_odd base generic_open.graph.physical
        generic_open.donor hR hO firstRoot generic_open.refL 2 3
    · exact SourceReceiverBaseline.constant_odd base generic_open.graph.physical
        generic_open.donor hR hO secondRoot generic_open.refR 2 3
  change CommutatorIdentities.cross (liftAffine f U x y)
    (liftAffine f J x y) (liftAffine f V x y) i j = _
  rw [lift_comm _ _ _ _ x y h0 i j]
  exact odd_multiple f ch i j x y

/-- The six complete matrix identities hold for every point of the
actual cubic in every commutative coefficient ring. -/
theorem on_cubic
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f cubic) x y = 0) :
    (∀ h : Fin 2,
      CommutatorIdentities.cross (Hright f x y) (Jleft f x y) (oddSlice f x y h) = 0 ∧
      CommutatorIdentities.cross (Hleft f x y) (Jright f x y) (oddSlice f x y h) = 0) ∧
    (∀ ch : Fin 2, CommutatorIdentities.odd (oddSlice f x y 0) (oddSlice f x y 1)
      (oddReference f x y ch) = 0) := by
  constructor
  · intro h
    constructor
    · ext i j
      simpa only [hz, mul_zero, Matrix.zero_apply] using left_entry f x y h i j
    · ext i j
      simpa only [hz, mul_zero, Matrix.zero_apply] using right_entry f x y h i j
  · intro ch
    ext i j
    simpa only [hz, mul_zero, Matrix.zero_apply] using odd_entry f x y ch i j

end MatrixIdentities

/-- Publication statement over the entire cubic coordinate ring,
not a chosen Hensel point or a rational/modular sample. -/
theorem publication_cubic_compatibility :
    let f := constants K cubic
    let x := coord K cubic 0
    let y := coord K cubic 1
    (∀ h : Fin 2,
      CommutatorIdentities.cross (Hright f x y) (Jleft f x y) (oddSlice f x y h) = 0 ∧
      CommutatorIdentities.cross (Hleft f x y) (Jright f x y) (oddSlice f x y h) = 0) ∧
    (∀ ch : Fin 2, CommutatorIdentities.odd (oddSlice f x y 0) (oddSlice f x y 1)
      (oddReference f x y ch) = 0) :=
  on_cubic (constants K cubic) (coord K cubic 0) (coord K cubic 1) (cubic_zero K cubic)

end
end Brent.Paper2.SpectralCompatibility.CubicIdealIdentity
