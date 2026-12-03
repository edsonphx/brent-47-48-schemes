import Brent.Paper2.Spectral.Marked.Bindings

/-! The original ordered aggregate indices and finite tensor sum.
These coordinates are independent of the absolute image geometry. -/
namespace Brent.Paper2.Geometry.AbsoluteAggregates
open scoped BigOperators
open MvPolynomial Core MarkedSpectral

abbrev Entry := Fin 8
abbrev AggregateIndex := Fin 2 × CoreEquation
abbrev Vars := Core.Base ⊕ AggregateIndex
abbrev P := MvPolynomial Vars Rat

def slot (g : Fin 2) (s : Fin 8) (m : Mode) (i : Entry) : FactorSlot :=
  (orderedLabel g s,m,i)

def aggregate {R : Type*} [CommRing R]
    (x : FactorSlot → R) (g : Fin 2) (e : CoreEquation) : R :=
  ∑ s : Fin 8, x (slot g s .u e.1)*x (slot g s .v e.2.1)*
    x (slot g s .w e.2.2)

end Brent.Paper2.Geometry.AbsoluteAggregates
