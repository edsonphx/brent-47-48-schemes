import Brent.Paper2.Nonlinear.TangentIdentity
import Brent.Paper2.Nonlinear.TangentPolynomialAlgebra

/-! Exact polynomial clearance of the original marked odd tangent.

The numerator below uses the original receiving pencil, its Pfaffian
adjugate, the fixed receiving rows, and the physical boundary donors.
It contains neither a reference inverse nor the donor operator `X`.
All bindings retain the original source and ordered roots. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentPolynomialCertificate

open PhysicalSource SourceAlternating SourceAffineBinding CubicBalance
open ActualNumerators ActualDonorCancellation ActualDonorDivision
open ActualAffineInverse ActualOddRulingDegree LeftScalar3 TangentClosure
open PhysicalReference (refR refJ0 refJ1 weightedZ rulingRatio)
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- A source polynomial linear in the second root. -/
def donorCoefficient (b : GraphBase F) (y : F) (h : Fin 2) : M8 :=
  Lrow b 0 * (y • Ba b h-Bc b h)+
    Lrow b 1 * ((y+cg b.physical) • Bc b h-b.A • Ba b h)

/-- The inverse-free, Pfaffian-cleared resolved donor. -/
def resolvedNumerator (b : GraphBase F) (x y : F) (h : Fin 2) : M8 :=
  refR b x * padj (Gfull b x) * donorCoefficient b y h

theorem reference_resolvent (b : GraphBase F)
    (u : UnitOpen b.physical) (x : F)
    (hd : (D b.physical 1).det≠0)
    (hR : (refR b x).det≠0) (hx : (shift (X b) x).det≠0) :
    refR b x * padj (Gfull b x) * Lrow b 1 =
      pg b x • inv (shift (X b) x) := by
  apply TangentPolynomialAlgebra.weighted_resolvent
    (refR b x) (refJ0 b x) (padj (Gfull b x))
    (Lfull b x) (Lrow b 1) (X b) (inv (shift (X b) x)) (pg b x) x
  · exact PhysicalReference.reference_linear b u hd x
  · exact full_J0 b u x hR
  · exact PhysicalReference.reference_inverse b x hR
  · exact inv_right _ hx

/-- This equality is valid for arbitrary roots `x,y`; no ruling,
eta relation, or numerical specialization enters its proof. -/
theorem resolvedNumerator_binding (b : GraphBase F)
    (u : UnitOpen b.physical) (x y : F) (h : Fin 2)
    (hd : (D b.physical 1).det≠0)
    (hR : (refR b x).det≠0) (hx : (shift (X b) x).det≠0) :
    resolvedNumerator b x y h = pg b x • TangentIdentity.resolved b x y h := by
  exact TangentPolynomialAlgebra.cleared_resolved
    (refR b x) (padj (Gfull b x)) (Lrow b 0) (Lrow b 1) (X b)
    (inv (shift (X b) x)) (Ba b h) (Bc b h) (pg b x) b.A (cg b.physical) y
    (Lrow_X b u hd) (reference_resolvent b u x hd hR hx)

/-- The exact cleared tangent scalar.  The two resolved donors use
opposite ordered roots, while both middle factors retain the original
left reference. -/
def clearedCertificate (b : GraphBase F) (l m : F) (i j : Fin 8) : F :=
  let A := receiverPart (EtaArchive.actualSource b)
  let J := padj (Gfull b l)*Lfull b l
  let Z := padj (weightedZ b)*Lfull b l
  ((pg b l*rulingD (rulingRatio b) m*(m-l)) • bracket Z (A 0) (A 1)+
    rulingD (rulingRatio b) m • polar J A (resolvedNumerator b l m)-
    rulingD (rulingRatio b) l • polar J A (resolvedNumerator b m l)) i j

/-- Every scalar factor is retained: the polynomial certificate is
exactly one original left Pfaffian times the original tangent scalar. -/
theorem clearedCertificate_binding (b : GraphBase F)
    (u : UnitOpen b.physical) (l m : F)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (hl : (refR b l).det≠0) (hm : (refR b m).det≠0)
    (hL : (Lfull b l).det≠0)
    (hsl : (shift (X b) l).det≠0) (hsm : (shift (X b) m).det≠0)
    (i j : Fin 8) :
    clearedCertificate b l m i j = pg b l*TangentIdentity.certificate b l m i j := by
  have hklm : resolvedNumerator b l m =
      fun h => pg b l • TangentIdentity.resolved b l m h :=
    funext fun h => resolvedNumerator_binding b u l m h hd hl hsl
  have hkml : resolvedNumerator b m l =
      fun h => pg b m • TangentIdentity.resolved b m l h :=
    funext fun h => resolvedNumerator_binding b u m l h hd hm hsm
  unfold clearedCertificate
  rw [← full_J0 b u l hl, ← full_J1 b u l hd hc hr hl hL, hklm, hkml]
  simp only [bracket_middle_smul, polar_middle_smul, TangentIdentity.polar_right_smul,
    TangentIdentity.certificate, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

end
end Brent.Paper2.Nonlinear.Receiving.TangentPolynomialCertificate

namespace Brent.Paper2.Nonlinear.TangentPolynomialCertificate

open Receiving PhysicalSource
open Receiving.ActualAffineInverse Receiving.ActualOddRulingDegree
open OddRankSource (K base firstRoot secondRoot)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

/-- The polynomial clearance is bound to the original marked field,
the original formal root, and its original ordered companion. -/
theorem marked_binding :
    Receiving.TangentPolynomialCertificate.clearedCertificate
      base firstRoot secondRoot 0 0 =
    pg base firstRoot*Receiving.TangentIdentity.certificate
      base firstRoot secondRoot 0 0 := by
  let o := OrderedCoverPhysicalUnits.actual_openChart 0 0
  exact Receiving.TangentPolynomialCertificate.clearedCertificate_binding
    base o.graph.physical firstRoot secondRoot
    (OrderedCoverPhysicalUnits.donor_reference 0)
    (Receiving.ActualRulingRatio.cgDen_ne base o.graph) o.r
    o.refL o.refR o.gramL o.shiftL o.shiftR 0 0

theorem marked_zero_iff :
    Receiving.TangentPolynomialCertificate.clearedCertificate
      base firstRoot secondRoot 0 0 = 0 ↔
    Receiving.TangentIdentity.certificate base firstRoot secondRoot 0 0 = 0 := by
  rw [marked_binding]
  have o := OrderedCoverPhysicalUnits.actual_openChart 0 0
  exact mul_eq_zero.trans (or_iff_right (pfG_ne base firstRoot o.refL o.gramL 0))

end
end Brent.Paper2.Nonlinear.TangentPolynomialCertificate
