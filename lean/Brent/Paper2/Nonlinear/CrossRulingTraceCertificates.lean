import Brent.Paper2.Nonlinear.CrossRankReferenceData
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Exact mixed-trace balances of the original graph-rank reference tables.

The eight ground coefficient identities imply the two affine trace identities
after every ring-homomorphism base change from the existing residue field.
In particular they apply over its free polynomial rings. No map from the
residue field into a characteristic-zero field is asserted.
-/
namespace Brent.Paper2.Nonlinear.CrossRulingTraceCertificates
open CrossRuling

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem right_trace_constant :
    Matrix.trace (block reference849.r 0 * block reference837.j0 0) =
      Matrix.trace (block reference849.r 1 * block reference837.j0 1) := by
  decide +kernel

theorem right_trace_inverse_linear :
    Matrix.trace (block reference849.r 0 * block reference837.j1 0) =
      Matrix.trace (block reference849.r 1 * block reference837.j1 1) := by
  decide +kernel

theorem right_trace_ruling_linear :
    Matrix.trace (block reference849.u 0 * block reference837.j0 0) =
      Matrix.trace (block reference849.u 1 * block reference837.j0 1) := by
  decide +kernel

theorem right_trace_bilinear :
    Matrix.trace (block reference849.u 0 * block reference837.j1 0) =
      Matrix.trace (block reference849.u 1 * block reference837.j1 1) := by
  decide +kernel

theorem left_trace_constant :
    Matrix.trace (block reference837.r 0 * block reference849.j0 0) =
      Matrix.trace (block reference837.r 1 * block reference849.j0 1) := by
  decide +kernel

theorem left_trace_inverse_linear :
    Matrix.trace (block reference837.r 0 * block reference849.j1 0) =
      Matrix.trace (block reference837.r 1 * block reference849.j1 1) := by
  decide +kernel

theorem left_trace_ruling_linear :
    Matrix.trace (block reference837.u 0 * block reference849.j0 0) =
      Matrix.trace (block reference837.u 1 * block reference849.j0 1) := by
  decide +kernel

theorem left_trace_bilinear :
    Matrix.trace (block reference837.u 0 * block reference849.j1 0) =
      Matrix.trace (block reference837.u 1 * block reference849.j1 1) := by
  decide +kernel

private theorem map_trace_mul {R : Type*} [CommRing R]
    (f : F →+* R) (a b : M 4) :
    Matrix.trace (f.mapMatrix a * f.mapMatrix b) = f (Matrix.trace (a*b)) := by
  calc
    _ = Matrix.trace (f.mapMatrix (a*b)) :=
      congrArg Matrix.trace (f.mapMatrix.map_mul a b).symm
    _ = _ := (AddMonoidHom.map_trace f (a*b)).symm

/-- The right mixed trace agrees after an arbitrary residue-field base change. -/
theorem mapped_right_trace {R : Type*} [CommRing R]
    (f : F →+* R) (c d : R) :
    Matrix.trace ((f.mapMatrix (block reference849.r 0) +
      d • f.mapMatrix (block reference849.u 0)) *
      (f.mapMatrix (block reference837.j0 0) +
        c • f.mapMatrix (block reference837.j1 0))) =
    Matrix.trace ((f.mapMatrix (block reference849.r 1) +
      d • f.mapMatrix (block reference849.u 1)) *
      (f.mapMatrix (block reference837.j0 1) +
        c • f.mapMatrix (block reference837.j1 1))) := by
  simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_add,Matrix.trace_smul,map_trace_mul,
    right_trace_constant,right_trace_inverse_linear,
    right_trace_ruling_linear,right_trace_bilinear]

/-- The left mixed trace agrees after an arbitrary residue-field base change. -/
theorem mapped_left_trace {R : Type*} [CommRing R]
    (f : F →+* R) (c d : R) :
    Matrix.trace ((f.mapMatrix (block reference837.r 0) +
      c • f.mapMatrix (block reference837.u 0)) *
      (f.mapMatrix (block reference849.j0 0) +
        d • f.mapMatrix (block reference849.j1 0))) =
    Matrix.trace ((f.mapMatrix (block reference837.r 1) +
      c • f.mapMatrix (block reference837.u 1)) *
      (f.mapMatrix (block reference849.j0 1) +
        d • f.mapMatrix (block reference849.j1 1))) := by
  simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_add,Matrix.trace_smul,map_trace_mul,
    left_trace_constant,left_trace_inverse_linear,
    left_trace_ruling_linear,left_trace_bilinear]

end Brent.Paper2.Nonlinear.CrossRulingTraceCertificates
