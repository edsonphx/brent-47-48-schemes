import Brent.Paper2.Nonlinear.AdjugatePencilCoefficients
import Brent.Paper2.Nonlinear.AlternatingScalarForms
import Brent.Paper2.Nonlinear.PfaffianAdjugate

/-! The original polynomial cofactor form, independent of its physical
normalization and spectral interpretation. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource
open PhysicalSource SourceAlternating
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def padj (O : M4 (K:=K)) : M4 (K:=K) := PfaffianAdjugate.adj (entries O)

def cofactorForm (O Z A B : M4 (K:=K)) : K :=
  Matrix.trace (A*padj O*B.transpose*Z)

end Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource
