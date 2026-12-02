import Brent.Paper2.Jacobian

/-! The integral Jacobian and its exact column scaling to the original
ordered rational DPS48 decomposition. These definitions do not depend on
any numerical rank certificate. -/
namespace Brent.Paper2
open scoped BigOperators

abbrev V48 := Variable Vertex Term48
abbrev E48 := EquationIndex Vertex

def JInt : Matrix E48 V48 Int :=
  fun e x => dps48Int.jacobianColumn x e.1 e.2.1 e.2.2

def jacScale (x : V48) : Rat :=
  match x.2.1 with | .u => 16 | .v => 16 | .w => 1

theorem scaled_column_eq (x : V48) :
    (JInt.map (Int.cast : Int → Rat)).col x =
      jacScale x • (fun e : E48 => (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2) := by
  funext e
  obtain ⟨s,m,a⟩ := x
  cases m with
  | u =>
    by_cases h : a = e.1 <;>
      simp [JInt, jacScale, Decomposition.jacobianColumn_eq, dps48,
        Matrix.col, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, h] <;> ring
  | v =>
    by_cases h : a = e.2.1 <;>
      simp [JInt, jacScale, Decomposition.jacobianColumn_eq, dps48,
        Matrix.col, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, h] <;> ring
  | w =>
    by_cases h : a = e.2.2 <;>
      simp [JInt, jacScale, Decomposition.jacobianColumn_eq, dps48,
        Matrix.col, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, h] <;> ring

/-- Actual rational Jacobian, in the original ordered coordinates. -/
def actualJacobian : Matrix E48 V48 Rat :=
  fun e x => (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2

end Brent.Paper2
