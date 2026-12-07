import Brent.Paper2.Nonlinear.CrossPolynomialOperatorCore
import Brent.Paper2.Nonlinear.PhysicalReference

/-! The original physical reference and polynomial operator data. These
definitions do not consume any archived rank or cubic witness. -/
namespace Brent.Paper2.Nonlinear.CrossPolynomialOperator

/-- The characteristic-zero reference data, with the exact definitions
already used in the physical source and the numerator proof. -/
noncomputable def physicalRef {K : Type*} [Field K] [DecidableEq K]
    (b : Receiving.GraphBase K) (l : K) : Ref K :=
  ⟨PhysicalReference.refR b l,PhysicalReference.refU b l,
    PhysicalReference.refJ0 b l,PhysicalReference.refJ1 b l,
    PhysicalReference.refS b l,PhysicalReference.refB b l⟩

noncomputable def physicalData {K : Type*} [Field K] [DecidableEq K]
    (b : Receiving.GraphBase K) (l m : K) : Data K :=
  ⟨physicalRef b l,physicalRef b m,l/b.physical.A,m/b.physical.A⟩

end Brent.Paper2.Nonlinear.CrossPolynomialOperator
