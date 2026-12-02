import Brent.Paper2.Nonlinear.Agent106QuadraticObstructionParity
import Brent.Paper2.Nonlinear.SourceReceiverBaseline

/-! Agent 70: remove the pure receiving J0 term from the actual
quadratic numerator before any six-variable expansion. The mixed
receiver/donor terms and the J1 terms are deliberately retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent106QuadraticObstruction
open PhysicalSource ActualNumerators ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree ActualAffineInverse CubicBalance SourceAffineBinding
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def receivingWeight (b : GraphBase F) (p : F) : F :=
  (p*cg b.physical+b.A*p^2-1)*Ec b

def donorNumerator (b : GraphBase F) (p x : F) (h : Fin 2) : M8 :=
  Lrow b 0*(rulingN b p x • Ba b h-rulingD p x • Bc b h)+
  Lrow b 1*((rulingN b p x+cg b.physical*rulingD p x) • Bc b h-
    (b.A*rulingD p x) • Ba b h)

theorem actual_F_split (b : GraphBase F) (p x : F) (h : Fin 2) :
    rulingF b p x h=receivingWeight b p • Gslice b x h+
      donorNumerator b p x h := by
  simp only [rulingF,receivingWeight,Gslice,Lfull_affine,donorNumerator,add_assoc]

/-- The physical receiver-only contribution to the J0 part is
identically symmetric in the two odd slices. The proof uses the
actual receiving normalization, not a commutation assumption. -/
theorem receiving_J0_cancel (b : GraphBase F) (u : UnitOpen b.physical)
    (hd : DonorAlgebra.delta b.physical≠0)
    (hR1 : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0)
    (x : F) (hx : (PhysicalReference.refR b x).det≠0) :
    Gslice b x 0*padj (Gfull b x)*Gslice b x 1=
      Gslice b x 1*padj (Gfull b x)*Gslice b x 0 := by
  have h (i j : Fin 2) :
      Gslice b x i*padj (Gfull b x)*Gslice b x j=
        pg b x • (Lfull b x*
          (R b.physical (oddIndex i)*PhysicalReference.refJ0 b x*
            R b.physical (oddIndex j))) := by
    unfold Gslice
    calc
      _ = Lfull b x*R b.physical (oddIndex i)*
          (padj (Gfull b x)*Lfull b x)*R b.physical (oddIndex j) := by
        noncomm_ring
      _ = _ := by
        rw [← full_J0 b u x hx]
        simp only [Matrix.mul_smul,Matrix.smul_mul]
        congr 1
        noncomm_ring
  rw [h 0 1,h 1 0]
  unfold PhysicalReference.refJ0
  rw [SourceReceiverBaseline.constant_odd b u hd hR1 hO x hx
    (oddIndex 0) (oddIndex 1)]

/-- The exact physical K2 with its entire pure receiver J0
contribution deleted. All remaining terms are actual original
matrices and carry their original weights. -/
theorem actual_K2_reduced (b : GraphBase F) (u : UnitOpen b.physical)
    (hd : DonorAlgebra.delta b.physical≠0)
    (hR1 : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0)
    (p x : F) (hx : (PhysicalReference.refR b x).det≠0) :
    let a := receivingWeight b p
    let H0 := donorNumerator b p x 0
    let H1 := donorNumerator b p x 1
    let S0 := Gslice b x 0
    let S1 := Gslice b x 1
    let P := padj (Gfull b x)
    let Z := padj (PhysicalReference.weightedZ b)
    K2 b p x=
      a • (S0*P*H1+H0*P*S1-S1*P*H0-H1*P*S0)+
      (H0*P*H1-H1*P*H0)+
      e b p x • ((2*a) • (S0*Z*S1-S1*Z*S0)+
        H0*Z*S1+S0*Z*H1-H1*Z*S0-S1*Z*H0) := by
  dsimp only
  have h := receiving_J0_cancel b u hd hR1 hO x hx
  unfold K2
  rw [actual_F_split b p x 0,actual_F_split b p x 1]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_add,smul_sub,smul_smul,h]
  module

end
end Brent.Paper2.Nonlinear.Receiving.Agent106QuadraticObstruction
