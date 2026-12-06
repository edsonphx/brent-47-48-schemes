import Brent.Paper2.Nonlinear.OddPolarizationData
import Brent.Paper2.Nonlinear.ActualDonorCancellation
import Brent.Paper2.Nonlinear.ActualOddRulingDegree

/-! Original inverse-free tangent numerator data, separate from the
formal-root specialization and the marked closure statements. -/
namespace Brent.Paper2.Nonlinear.Receiving.TangentPolynomialCertificate

open PhysicalSource SourceAlternating SourceAffineBinding
open ActualNumerators ActualDonorCancellation ActualDonorDivision
open ActualAffineInverse ActualOddRulingDegree LeftScalar3
open PhysicalReference (refR weightedZ rulingRatio)
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- A source polynomial linear in the second root. -/
def donorCoefficient (b : GraphBase F) (y : F) (h : Fin 2) : M8 :=
  Lrow b 0 * (y • Ba b h-Bc b h)+
    Lrow b 1 * ((y+cg b.physical) • Bc b h-b.A • Ba b h)

/-- The inverse-free, Pfaffian-cleared resolved donor. -/
def resolvedNumerator (b : GraphBase F) (x y : F) (h : Fin 2) : M8 :=
  refR b x * padj (Gfull b x) * donorCoefficient b y h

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

end
end Brent.Paper2.Nonlinear.Receiving.TangentPolynomialCertificate
