import Brent.Paper2.Nonlinear.ActualDonorDivision
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsEta
import Brent.Paper2.Nonlinear.DonorAlgebra
import Brent.Paper2.SpectralCompatibility.FullFieldCompatibility

/-! The manuscript's E1 and E2 with the original four slot weights,
all matrix entries, and the actual right-product donor convention. -/
namespace Brent.Paper2.SpectralCompatibility.DonorCorrectionBinding

open Nonlinear Nonlinear.Receiving
open Nonlinear.Receiving.GraphReflection (GraphOpen)
open Nonlinear.Receiving.ActualDonorDivision
open Nonlinear.Receiving.DonorDivisionActualCoefficients
open scoped BigOperators

section Physical
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def sourceWeights (b : GraphBase F) : Fin 4 → F :=
  ![b.r,b.s,b.s*b.r^2,b.s^2*b.r]

def archivedDenominator (b : GraphBase F) : F :=
  EtaArchive.denominator b.A b.T b.s b.r b.z b.physical.w

def archivedEntry (b : GraphBase F) (s j : Fin 4) : F :=
  EtaArchive.slot b.A b.T b.z b.physical.w s j

theorem archived_last_entry (b : GraphBase F) (s : Fin 4) :
    archivedEntry b s 3 = -archivedEntry b s 0 := by
  rfl

def archivedNumerator (b : GraphBase F) (j : Fin 4) : F :=
  ∑ s : Fin 4, sourceWeights b s * archivedEntry b s j

theorem archivedNumerator_last (b : GraphBase F) :
    archivedNumerator b 3 = -archivedNumerator b 0 := by
  simp only [archivedNumerator, archived_last_entry, mul_neg, Finset.sum_neg_distrib]

/-- E1 for every row-major entry, including the fourth encoded slot. -/
theorem correction_E1 (b : GraphBase F) (i j : Fin 2) :
    etaMatrix b i j =
      archivedNumerator b (Fin.ofNat 4 (2*i.val+j.val)) / archivedDenominator b := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · change -EtaArchive.correction b 0 =
      archivedNumerator b 3 / archivedDenominator b
    rw [archivedNumerator_last, neg_div] <;> rfl

theorem trace_zero (b : GraphBase F) :
    etaMatrix b 0 0 + etaMatrix b 1 1 = 0 := by
  change EtaArchive.correction b 0 + -EtaArchive.correction b 0 = 0
  exact add_neg_cancel _

def Y (b : GraphBase F) (h : Fin 4) : PhysicalSource.M8 (K:=F) :=
  PhysicalSource.D b.physical h * inv (PhysicalSource.D b.physical 1)

def mixedY (b : GraphBase F) (T : Matrix (Fin 2) (Fin 2) F) (h : Fin 2) :
    PhysicalSource.M8 (K:=F) :=
  T h 0 • Y b 2 + T h 1 • Y b 3

theorem mixedY_binding (b : GraphBase F) (T : Matrix (Fin 2) (Fin 2) F) (h : Fin 2) :
    mixedY b T h =
      fullMix b T h * inv (PhysicalSource.D b.physical 1) := by
  simp only [mixedY, Y, fullMix, Matrix.add_mul, Matrix.smul_mul]

theorem X_binding (b : GraphBase F) : Receiving.X b = Y b 0 := by
  rw [Receiving.X, cache_eq] <;> rfl

/-- The code's Q is the polynomial Q(-X) of the manuscript. -/
theorem Q_binding (b : GraphBase F) :
    Receiving.Q b =
      Y b 0 * Y b 0 - PhysicalSource.cg b.physical • Y b 0 -
        b.A • (1 : PhysicalSource.M8 (K:=F)) := by
  rw [Receiving.Q, cache_eq, X_binding]

theorem X_commutes_mixedY (b : GraphBase F) (u : GraphOpen b)
    (T : Matrix (Fin 2) (Fin 2) F) (h : Fin 2) :
    Commute (Receiving.X b) (mixedY b T h) := by
  have h2 : Commute (Y b 0) (Y b 2) :=
    DonorAlgebra.physical_commutes_of_source b.physical u.physical 0 2
  have h3 : Commute (Y b 0) (Y b 3) :=
    DonorAlgebra.physical_commutes_of_source b.physical u.physical 0 3
  rw [X_binding]
  show Y b 0 * mixedY b T h = mixedY b T h * Y b 0
  simp only [mixedY, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, h2.eq, h3.eq]

theorem Q_commutes_mixedY (b : GraphBase F) (u : GraphOpen b)
    (T : Matrix (Fin 2) (Fin 2) F) (h : Fin 2) :
    Commute (Receiving.Q b) (mixedY b T h) := by
  let x := Y b 0
  let y := mixedY b T h
  have hc : Commute x y := by
    simpa only [x, y, X_binding] using X_commutes_mixedY b u T h
  have hxx : (x*x)*y = y*(x*x) := by
    calc
      (x*x)*y = x*(x*y) := mul_assoc _ _ _
      _ = x*(y*x) := by rw [hc.eq]
      _ = (x*y)*x := (mul_assoc _ _ _).symm
      _ = (y*x)*x := by rw [hc.eq]
      _ = y*(x*x) := mul_assoc _ _ _
  rw [Q_binding]
  show (x*x - PhysicalSource.cg b.physical • x -
      b.A • (1 : PhysicalSource.M8 (K:=F))) * y =
    y * (x*x - PhysicalSource.cg b.physical • x -
      b.A • (1 : PhysicalSource.M8 (K:=F)))
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, hc.eq, hxx]

/-- E2 in the manuscript's right-product order, without transposition
or new denominator assumptions. -/
theorem correction_E2_on_open (b : GraphBase F) (u : GraphOpen b)
    (hd : (PhysicalSource.D b.physical 1).det ≠ 0)
    (hl : (Lrow b 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) (h : Fin 2) :
    mixedY b (etaMatrix b) h * Receiving.Q b =
      mixedY b (boundaryMatrix b 0) h * Receiving.X b +
        mixedY b (boundaryMatrix b 2) h := by
  have hp := normalized_division b u hd hl hr he h
  simp only [← mixedY_binding] at hp
  rw [(Q_commutes_mixedY b u (etaMatrix b) h).eq,
    (X_commutes_mixedY b u (boundaryMatrix b 0) h).eq] at hp
  exact hp

end Physical

noncomputable section
open Nonlinear.RankSource (base)
open Nonlinear.MarkedDescentChart (generic_open)
open Nonlinear.OrderedCoverPhysicalUnits
abbrev K := Nonlinear.RankSource.K
local instance : DecidableEq K := Classical.decEq _

theorem original_denominators :
    archivedDenominator base ≠ 0 ∧
    (EtaArchive.factors base.A base.T base.z base.physical.w 8) *
      (EtaArchive.factors base.A base.T base.z base.physical.w 9) ≠ 0 ∧
    ((EtaArchive.factors base.A base.T base.z base.physical.w 8) *
      (EtaArchive.factors base.A base.T base.z base.physical.w 9)) *
      (EtaArchive.factors base.A base.T base.z base.physical.w 11) ≠ 0 :=
  ⟨eta_den_nonzero, eta_slot_den_nonzero, eta_slot_den_with_A_nonzero⟩

theorem original_etaDen : EtaDivisionData.etaDen base.physical ≠ 0 := by
  rw [← EtaDivisionData.etaDen_binding]
  exact eta_den_nonzero

theorem original_Lrow : (Lrow base 1).det ≠ 0 := by
  rw [Lrow, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (receiver_reference 0) (omega_nonzero 0)

/-- The full donor-correction statement over the original generic
field, with no remaining regularity hypotheses at the call site. -/
theorem publication_donor_correction :
    (∀ i j : Fin 2, etaMatrix base i j =
      archivedNumerator base (Fin.ofNat 4 (2*i.val+j.val)) / archivedDenominator base) ∧
    (etaMatrix base 0 0 + etaMatrix base 1 1 = 0) ∧
    archivedDenominator base ≠ 0 ∧
    (∀ h : Fin 2, mixedY base (etaMatrix base) h * Receiving.Q base =
      mixedY base (boundaryMatrix base 0) h * Receiving.X base +
        mixedY base (boundaryMatrix base 2) h) :=
  ⟨correction_E1 base, trace_zero base, original_denominators.1,
    correction_E2_on_open base generic_open.graph (donor_reference 0)
      original_Lrow generic_open.r original_etaDen⟩

end
end Brent.Paper2.SpectralCompatibility.DonorCorrectionBinding
