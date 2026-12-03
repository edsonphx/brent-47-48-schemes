import Brent.Paper2.Nonlinear.CrossRulingReferenceBlocks
import Brent.Paper2.Nonlinear.SmallDetCore

/-! Exact companion bases for the four original reference operators
in the residue field of the graph-rank witness. Each basis consists of
the original columns `e₀, A e₀, e₁, A e₁`, where `A` is the parity block
of the original product `U * J₀`. The displayed inverse matrices are
certificates for these bases. No characteristic-zero inference is made.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingReferenceCompanion

open CrossRuling CrossRulingReferenceBlocks

/-- The parity block of the unchanged eight-dimensional product. -/
def referenceOperator (r : Ref) (g : Fin 2) : M 4 := block (r.u*r.j0) g

/-- The four columns are taken directly from the original operator. -/
def referenceBasis (r : Ref) (g : Fin 2) : M 4 :=
  fun i j => ![(1 : M 4) i 0,referenceOperator r g i 0,
    (1 : M 4) i 1,referenceOperator r g i 1] j

/-- Two copies of the companion matrix of `X²-s*X+b`. -/
def companion (s b : F) : M 4 :=
  !![0,-b,0,0; 1,s,0,0; 0,0,0,-b; 0,0,1,s]

private theorem operator837_blocks (g : Fin 2) :
    referenceOperator reference837 g=block reference837.u g*block reference837.j0 g := by
  fin_cases g <;> apply Matrix.ext <;> decide +kernel

private theorem operator849_blocks (g : Fin 2) :
    referenceOperator reference849 g=block reference849.u g*block reference849.j0 g := by
  fin_cases g <;> apply Matrix.ext <;> decide +kernel

private theorem reference837_j0_even : block reference837.j0 0 =
    !![323,465,563,621; 1020,462,348,467;
       585,170,569,543; 233,72,1020,506] := by
  apply Matrix.ext
  decide +kernel

private theorem reference837_j0_odd : block reference837.j0 1 =
    !![512,596,437,200; 875,531,847,163;
       819,85,413,758; 627,305,617,752] := by
  apply Matrix.ext
  decide +kernel

private theorem reference849_j0_even : block reference849.j0 0 =
    !![309,215,137,512; 338,145,800,921;
       209,148,879,408; 269,162,452,957] := by
  apply Matrix.ext
  decide +kernel

private theorem reference849_j0_odd : block reference849.j0 1 =
    !![598,270,625,765; 669,198,621,140;
       701,74,551,506; 645,431,204,1000] := by
  apply Matrix.ext
  decide +kernel

def basisTable837 (g : Fin 2) : M 4 :=
  if g=0 then
    !![1,890,0,1001; 0,650,1,723; 0,651,0,163; 0,103,0,768]
  else
    !![1,816,0,161; 0,968,1,797; 0,503,0,592; 0,562,0,871]

def basisTable849 (g : Fin 2) : M 4 :=
  if g=0 then
    !![1,771,0,757; 0,60,1,609; 0,980,0,948; 0,693,0,201]
  else
    !![1,967,0,547; 0,300,1,413; 0,351,0,474; 0,857,0,894]

/-- Exact columns of the original reference-837 operators. -/
theorem basis837_eq (g : Fin 2) :
    referenceBasis reference837 g=basisTable837 g := by
  fin_cases g <;>
    simp only [referenceBasis,operator837_blocks,
      reference837_u_even,reference837_u_odd,
      reference837_j0_even,reference837_j0_odd]
  all_goals apply Matrix.ext
  all_goals decide +kernel

/-- Exact columns of the original reference-849 operators. -/
theorem basis849_eq (g : Fin 2) :
    referenceBasis reference849 g=basisTable849 g := by
  fin_cases g <;>
    simp only [referenceBasis,operator849_blocks,
      reference849_u_even,reference849_u_odd,
      reference849_j0_even,reference849_j0_odd]
  all_goals apply Matrix.ext
  all_goals decide +kernel

def basisInverse837 (g : Fin 2) : M 4 :=
  if g=0 then
    !![1,0,384,211; 0,0,800,128; 0,1,303,190; 0,0,701,40]
  else
    !![1,0,110,20; 0,0,99,64; 0,1,37,621; 0,0,861,56]

def basisInverse849 (g : Fin 2) : M 4 :=
  if g=0 then
    !![1,0,455,705; 0,0,969,931; 0,1,867,449; 0,0,225,610]
  else
    !![1,0,590,92; 0,0,744,976; 0,1,392,791; 0,0,623,854]

/-- Check one product for the original square basis and derive the other
algebraically, avoiding a second reduction of the same inverse data. -/
theorem basis837_inverse (g : Fin 2) :
    basisInverse837 g*referenceBasis reference837 g=1 ∧
      referenceBasis reference837 g*basisInverse837 g=1 := by
  have h : basisInverse837 g*referenceBasis reference837 g=1 := by
    rw [basis837_eq]
    fin_cases g <;> apply Matrix.ext <;> decide +kernel
  exact ⟨h, Matrix.mul_eq_one_comm.mp h⟩

theorem basis849_inverse (g : Fin 2) :
    basisInverse849 g*referenceBasis reference849 g=1 ∧
      referenceBasis reference849 g*basisInverse849 g=1 := by
  have h : basisInverse849 g*referenceBasis reference849 g=1 := by
    rw [basis849_eq]
    fin_cases g <;> apply Matrix.ext <;> decide +kernel
  exact ⟨h, Matrix.mul_eq_one_comm.mp h⟩

theorem basis837_det (g : Fin 2) :
    (referenceBasis reference837 g).det=(775 : F) := by
  rw [← SmallDet.det4_eq,basis837_eq]
  fin_cases g <;> decide +kernel

theorem basis849_det (g : Fin 2) :
    (referenceBasis reference849 g).det=(534 : F) := by
  rw [← SmallDet.det4_eq,basis849_eq]
  fin_cases g <;> decide +kernel

/-- The two original invariant planes have the same companion
matrix, with the unchanged reference trace and constant coefficient. -/
theorem operator837_companion (g : Fin 2) :
    referenceOperator reference837 g*referenceBasis reference837 g=
      referenceBasis reference837 g*companion reference837.s reference837.b := by
  fin_cases g <;>
    simp only [basis837_eq,operator837_blocks,
      reference837_u_even,reference837_u_odd,
      reference837_j0_even,reference837_j0_odd]
  all_goals apply Matrix.ext
  all_goals decide +kernel

theorem operator849_companion (g : Fin 2) :
    referenceOperator reference849 g*referenceBasis reference849 g=
      referenceBasis reference849 g*companion reference849.s reference849.b := by
  fin_cases g <;>
    simp only [basis849_eq,operator849_blocks,
      reference849_u_even,reference849_u_odd,
      reference849_j0_even,reference849_j0_odd]
  all_goals apply Matrix.ext
  all_goals decide +kernel

end Brent.Paper2.Nonlinear.CrossRulingReferenceCompanion
