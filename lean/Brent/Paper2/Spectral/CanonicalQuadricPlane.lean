import Brent.Paper2.Spectral.CanonicalTargetIdentities
import Brent.Paper2.Spectral.QuadricPlane

/-! The varying common-quadric plane of the five canonical target
pencils. The coefficients are explicit rational functions of the
four target parameters and the two free quadric parameters. This
replaces a pointwise three-row solve by a full-field formula on
the canonical denominator open. -/
namespace Brent.Paper2.Spectral.CanonicalTargets
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def planeCoefficient (A T s r : K) (g : Fin 5) (xi zeta : K)
    (i : Fin 3) : K :=
  -(relation A T s r g i 2 / denom A T s r g) -
    xi * (relation A T s r g i 0 / denom A T s r g) -
    zeta * (relation A T s r g i 1 / denom A T s r g)

def quadricCoefficient (A T s r : K) (g : Fin 5) (xi zeta : K) :
    Fin 5 → K :=
  ![planeCoefficient A T s r g xi zeta 1,
    planeCoefficient A T s r g xi zeta 0,
    planeCoefficient A T s r g xi zeta 2,xi,zeta]

theorem free_coefficients (A T s r : K) (g : Fin 5) (xi zeta : K) :
    quadricCoefficient A T s r g xi zeta 3 = xi ∧
    quadricCoefficient A T s r g xi zeta 4 = zeta := by
  simp [quadricCoefficient]

/-- The full target quadric holds identically, not just at the
rational anchor and not just modulo the chosen prime. -/
theorem target_quadric (A T s r : K) (g : Fin 5)
    (hu : unitOpen A T s r g) (hd : denom A T s r g ≠ 0)
    (xi zeta : K) :
    let f := normalized A T s r g
    let q := quadricCoefficient A T s r g xi zeta
    f 0 * f 0 + q 0 • f 0 + q 1 • (1 : M (K:=K)) +
      q 2 • (f 2 * f 2) + q 3 • (f 1 * f 2) +
      q 4 • (f 1 * f 1) = 0 := by
  dsimp only
  ext i j
  have h0 := congrArg (fun m : M (K:=K) => m i j)
    (word_span A T s r g hu hd 0)
  have h1 := congrArg (fun m : M (K:=K) => m i j)
    (word_span A T s r g hu hd 1)
  have h2 := congrArg (fun m : M (K:=K) => m i j)
    (word_span A T s r g hu hd 2)
  simp [baseWord,extraWord,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Fin.sum_univ_succ] at h0 h1 h2
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.zero_apply]
  rw [h2,h0,h1]
  simp [quadricCoefficient,planeCoefficient]
  ring

/-- The same formula produces the solution of the three base-word
linear equations with the two free coefficients fixed. -/
theorem plane_identity (A T s r : K) (g : Fin 5)
    (hu : unitOpen A T s r g) (hd : denom A T s r g ≠ 0)
    (xi zeta : K) :
    (∑ i : Fin 3, planeCoefficient A T s r g xi zeta i •
      baseWord A T s r g i) +
      xi • extraWord A T s r g 0 +
      zeta • extraWord A T s r g 1 +
      extraWord A T s r g 2 = 0 := by
  ext i j
  have h0 := congrArg (fun m : M (K:=K) => m i j)
    (word_span A T s r g hu hd 0)
  have h1 := congrArg (fun m : M (K:=K) => m i j)
    (word_span A T s r g hu hd 1)
  have h2 := congrArg (fun m : M (K:=K) => m i j)
    (word_span A T s r g hu hd 2)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h0 h1 h2
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.zero_apply]
  rw [h0,h1,h2]
  simp [planeCoefficient,Fin.sum_univ_succ]
  ring

end Brent.Paper2.Spectral.CanonicalTargets
