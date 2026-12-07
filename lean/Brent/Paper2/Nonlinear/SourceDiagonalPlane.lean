import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The original even donor and reflected receiving diagonals lie in
one explicit two-dimensional plane.  Its defining equations retain
all physical graph coordinates; no anchor or formal-root replacement
is involved.  The plane is isotropic for the quadratic form controlling
the dependence of the even determinant difference on the source frame. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def diagonalPlaneScale (b : Base K) : K :=
  b.z * G b / (b.w * (b.A+1)^2 * (k b)^3 * (b.w+b.z) * (b.z+2))

def diagonalPlaneTwo (b : Base K) (d₀ d₁ : K) : K :=
  diagonalPlaneScale b *
    ((b.A-b.T)*(k b)^2*d₀ - b.A*(b.T+1)*(b.A+1)*k b*d₁)

def diagonalPlaneThree (b : Base K) (d₀ d₁ : K) : K :=
  -diagonalPlaneScale b *
    (b.T*(b.T+1)*(b.A+1)*k b*d₀ + b.T*(b.A-b.T)*(b.A+1)^2*d₁)

def diagonalQuadric (b : Base K) (d : Fin 4 → K) : K :=
  b.T*(b.A-b.T)*(b.A+1)^2*d 1*d 2 -
    b.A*(b.T+1)*(b.A+1)*k b*d 1*d 3 +
    (b.A-b.T)*(k b)^2*d 0*d 3 +
    b.T*(b.T+1)*(b.A+1)*k b*d 0*d 2

theorem diagonalQuadric_of_plane (b : Base K) (d : Fin 4 → K)
    (h₂ : d 2 = diagonalPlaneTwo b (d 0) (d 1))
    (h₃ : d 3 = diagonalPlaneThree b (d 0) (d 1)) :
    diagonalQuadric b d = 0 := by
  unfold diagonalQuadric
  rw [h₂, h₃]
  unfold diagonalPlaneTwo diagonalPlaneThree
  ring

/-- Both original even donor diagonals satisfy the same two linear
equations on exactly the visible source denominator open. -/
theorem E_even_plane (b : Base K) (u : UnitOpen b) (h : Fin 2) :
    E b (Fin.castLE (by decide) h) 2 =
      diagonalPlaneTwo b (E b (Fin.castLE (by decide) h) 0)
        (E b (Fin.castLE (by decide) h) 1) ∧
    E b (Fin.castLE (by decide) h) 3 =
      diagonalPlaneThree b (E b (Fin.castLE (by decide) h) 0)
        (E b (Fin.castLE (by decide) h) 1) := by
  fin_cases h <;>
    constructor <;>
    dsimp [E, Eraw, columnSign, diagonalPlaneTwo, diagonalPlaneThree,
      diagonalPlaneScale]
  all_goals
    field_simp [k, u.A, u.T, u.A1, u.k, u.w, u.wz, u.z2, u.G]
    simp only [G, G0, k, f, W, L]
    ring

/-- The original reflected even receiving diagonals lie in that
same plane.  This uses their prescribed reflection and column order. -/
theorem Eprime_even_plane (b : Base K) (u : UnitOpen b) (h : Fin 2) :
    Eprime b (Fin.castLE (by decide) h) 2 =
      diagonalPlaneTwo b (Eprime b (Fin.castLE (by decide) h) 0)
        (Eprime b (Fin.castLE (by decide) h) 1) ∧
    Eprime b (Fin.castLE (by decide) h) 3 =
      diagonalPlaneThree b (Eprime b (Fin.castLE (by decide) h) 0)
        (Eprime b (Fin.castLE (by decide) h) 1) := by
  fin_cases h <;>
    constructor <;>
    dsimp [Eprime, Eraw, pair, reflectScale, diagonalPlaneTwo,
      diagonalPlaneThree, diagonalPlaneScale]
  all_goals
    field_simp [k, u.A, u.T, u.A1, u.k, u.w, u.wz, u.z, u.z2, u.G]
    simp only [G, G0, k, f, W, L]
    ring

end Brent.Paper2.Nonlinear.PhysicalSource
