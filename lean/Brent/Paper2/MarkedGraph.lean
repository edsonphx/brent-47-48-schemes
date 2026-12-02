import Brent.Paper2.ActualGraph
import Mathlib

/-! The reciprocal marked graph matrix, with cancellation of the
factors A-T and T+1 before specializing. These are the explicit
formulas in verify_graph.py. The equality to the independent archived
eight-entry original graph table is not asserted by these lemmas. -/
namespace Brent.Paper2.MarkedGraph

open ActualGraph

section Field
variable {F : Type*} [Field F]

def rawP (A T c : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(A-T)*(c-1)/(2*T),(A+T^2)*(T+1)/(2*T*(A+1));
     c*(T+1)/(2*T),0]

def rawQ (A T : F) : Matrix (Fin 2) (Fin 2) F :=
  !![2*A*(A-T)/q A T,-2*A*(A+T^2)*(T+1)/((A+1)*q A T);
     2*A*(T+1)/q A T,2*(A-T)*(A+T^2)/((A+1)*q A T)]

def had (A T : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(A+T)/(A-T),-(T-1)/(T+1);
     -(T-1)/(T+1),(A+T)/(A-T)]

def rawEven (A T c v z : F) : Matrix (Fin 2) (Fin 2) F :=
  (v*z) • rawP A T c+(z+1) • rawQ A T

def rawOdd (A T c v z : F) : Matrix (Fin 2) (Fin 2) F :=
  fun i j => rawEven A T c v z i j*had A T i j/(z+1)

/-- Factorized entries. In particular the first and fourth entries of
the even block visibly contain A-T; both off-diagonal entries contain
T+1. -/
def entry00 (A T c v z : F) : F :=
  v*z*(c-1)/(2*T)+(z+1)*2*A/q A T

def entry01 (A T v z : F) : F :=
  (A+T^2)/(A+1)*(v*z/(2*T)-(z+1)*2*A/q A T)

def entry10 (A T c v z : F) : F :=
  v*z*c/(2*T)+(z+1)*2*A/q A T

def entry11 (A T z : F) : F :=
  (z+1)*2*(A+T^2)/((A+1)*q A T)

def regularEven (A T c v z : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(A-T)*entry00 A T c v z,(T+1)*entry01 A T v z;
     (T+1)*entry10 A T c v z,(A-T)*entry11 A T z]

def regularOdd (A T c v z : F) : Matrix (Fin 2) (Fin 2) F :=
  !![(A+T)*entry00 A T c v z/(z+1),-(T-1)*entry01 A T v z/(z+1);
     -(T-1)*entry10 A T c v z/(z+1),(A+T)*entry11 A T z/(z+1)]

theorem even_eq (A T c v z : F) (h2 : (2 : F)≠0)
    (hT : T≠0) (hA : A+1≠0) (hq : q A T≠0) :
    rawEven A T c v z=regularEven A T c v z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rawEven,rawP,rawQ,regularEven,entry00,entry01,entry10,entry11,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [h2,hT,hA,hq] <;> ring

theorem odd_eq (A T c v z : F) (h2 : (2 : F)≠0)
    (hT : T≠0) (hA : A+1≠0) (hq : q A T≠0)
    (hAT : A-T≠0) (hTp : T+1≠0) (hz : z+1≠0) :
    rawOdd A T c v z=regularOdd A T c v z := by
  unfold rawOdd
  rw [even_eq A T c v z h2 hT hA hq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [regularEven,regularOdd,had] <;>
    field_simp [hAT,hTp,hz] <;> ring

/-- At v nonzero this is precisely v times the generic even graph
matrix z P + y Q, where y=(z+1)/v. -/
theorem even_reciprocal (A T c v z : F) (hv : v≠0) :
    rawEven A T c v z =
      v • (z • rawP A T c+((z+1)/v) • rawQ A T) := by
  ext i j
  simp only [rawEven,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [hv] <;> ring

end Field

section Mark
/-- All denominators of the reduced expressions are units at the mark
over the rational field. A-T is deliberately not on this list. -/
theorem marked_units :
    (2 : Rat)*1 ≠ 0 ∧ (1 : Rat)+1 ≠ 0 ∧
    q (1 : Rat) 1 ≠ 0 ∧ regZ (0 : Rat) (-2)+1 ≠ 0 ∧
    regG1 (1 : Rat) 1 0 (-2) ≠ 0 := by
  norm_num [q,regZ,marked_denominator]

theorem marked_even :
    regularEven (1 : Rat) 1 (regC 1 1 0 (-2)) 0 (regZ 0 (-2)) =
      !![0,1;-1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [regularEven,entry00,entry01,entry10,entry11,regZ,marked_c,q]

theorem marked_odd :
    regularOdd (1 : Rat) 1 (regC 1 1 0 (-2)) 0 (regZ 0 (-2)) =
      (1 : Matrix (Fin 2) (Fin 2) Rat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [regularOdd,entry00,entry01,entry10,entry11,regZ,marked_c,q,
      Matrix.one_apply]

theorem marked_det_even :
    (regularEven (1 : Rat) 1 (regC 1 1 0 (-2)) 0 (regZ 0 (-2))).det=1 := by
  rw [marked_even,Matrix.det_fin_two]
  norm_num

theorem marked_det_odd :
    (regularOdd (1 : Rat) 1 (regC 1 1 0 (-2)) 0 (regZ 0 (-2))).det=1 := by
  rw [marked_odd,Matrix.det_one]

end Mark
end Brent.Paper2.MarkedGraph
