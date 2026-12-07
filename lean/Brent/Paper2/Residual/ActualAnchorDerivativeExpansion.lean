import Brent.Algebra.LeftLinearRecurrence
import Brent.Paper2.Residual.ActualAnchorBasisDerivative
import Brent.Paper2.Residual.DerivativeWordFactors

/-! Structural expansion of the original cached physical derivative.
The generator, reference, power basis and recurrence retain their original
definitions. The wrapped power-basis indices are preserved for every n.
No equality with a copied natural-number table is assumed here. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators

/-- Expand the original inhomogeneous recurrence without evaluating its matrices. -/
theorem basis_derivative_closed_form (g : Fin 2) (dR dG : M) (n : Nat) :
    basisDerivative g dR dG n =
      gen g ^ n * dR +
        ∑ i ∈ Finset.range n,
          gen g ^ (n - 1 - i) * dG * powerBasis g (Fin.ofNat 8 i) := by
  exact Brent.Algebra.LeftLinearRecurrence.closed_form
    (gen g) dG dR (fun i => powerBasis g (Fin.ofNat 8 i))
    (basisDerivative g dR dG) rfl (fun _ => cache_eq _) n

/-- A pure reference variation follows the original left powers. -/
theorem basis_derivative_reference (g : Fin 2) (dR : M) (n : Nat) :
    basisDerivative g dR 0 n = gen g ^ n * dR := by
  simpa only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero] using
    (basis_derivative_closed_form g dR 0 n)

/-- A pure generator variation is the original ordered forcing convolution. -/
theorem basis_derivative_generator (g : Fin 2) (dG : M) (n : Nat) :
    basisDerivative g 0 dG n =
      ∑ i ∈ Finset.range n,
        gen g ^ (n - 1 - i) * dG * powerBasis g (Fin.ofNat 8 i) := by
  simpa only [mul_zero, zero_add] using
    (basis_derivative_closed_form g 0 dG n)

/-- A matrix-unit reference variation has one original power entry as its factor. -/
theorem basis_derivative_reference_entry (g : Fin 2) (a b r c : I) (n : Nat) :
    basisDerivative g (Matrix.single a b (1 : F)) 0 n r c =
      (gen g ^ n) r a * (1 : M) b c := by
  simpa only [basis_derivative_reference, mul_one] using
    (Brent.Paper2.Residual.DerivativeWordFactors.single_entry
      (gen g ^ n) (1 : M) a b r c)

/-- Each generator matrix unit gives the exact ordered sum of two scalar factors. -/
theorem basis_derivative_generator_entry (g : Fin 2) (a b r c : I) (n : Nat) :
    basisDerivative g 0 (Matrix.single a b (1 : F)) n r c =
      ∑ i ∈ Finset.range n,
        (gen g ^ (n - 1 - i)) r a * powerBasis g (Fin.ofNat 8 i) b c := by
  have h := congrFun (congrFun
    (basis_derivative_generator g (Matrix.single a b (1 : F)) n) r) c
  simpa only [Matrix.sum_apply,
    Brent.Paper2.Residual.DerivativeWordFactors.single_entry] using h

end Brent.Paper2.Residual.ActualAnchor
