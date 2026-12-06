import Brent.Equations
import Brent.Paper2.Data.Base
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-! The unchanged centered equations and formal quotient at an ordered
Brent solution. These definitions require no chosen Jacobian minor
or inverse-function construction. -/
namespace Brent.Paper2.Formal
open scoped BigOperators
open MvPowerSeries

variable {r : Nat}
variable {k : Type} [CommRing k] [Nontrivial k]

/-! ### Centered equations at a solution -/

/-- The decomposition with coordinates `g`. -/
def ofCoords {R : Type} (g : (Variable Vertex (Fin r)) → R) : Decomposition R Vertex (Fin r) :=
  ⟨fun s a => g (s, .u, a), fun s a => g (s, .v, a), fun s a => g (s, .w, a)⟩

theorem eval₂_equation_gen {R : Type} [CommRing R] (f : k →+* R) (g : (Variable Vertex (Fin r)) → R)
    (abc : EquationIndex Vertex) :
    MvPolynomial.eval₂Hom f g (equation k Vertex (Fin r) abc.1 abc.2.1 abc.2.2) =
      (ofCoords g).entry abc.1 abc.2.1 abc.2.2 - f (matrixMultiplicationEntry k abc.1 abc.2.1 abc.2.2) := by
  simp only [equation, map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, Decomposition.entry, ofCoords]

/-- The Brent equation centered at `q`. -/
noncomputable def eqAt (q : Decomposition k Vertex (Fin r))
    (abc : EquationIndex Vertex) : MvPowerSeries (Variable Vertex (Fin r)) k :=
  MvPolynomial.eval₂Hom C (fun x => C (q.coordinates x) + X x)
    (equation k Vertex (Fin r) abc.1 abc.2.1 abc.2.2)

/-- The centered Brent ideal at `q`. -/
noncomputable def idealAt (q : Decomposition k Vertex (Fin r)) :
    Ideal (MvPowerSeries (Variable Vertex (Fin r)) k) :=
  Ideal.span (Set.range (eqAt q))

/-- The formal local ring of the Brent scheme at `q`. -/
abbrev AhatAt (q : Decomposition k Vertex (Fin r)) := MvPowerSeries (Variable Vertex (Fin r)) k ⧸ idealAt q

theorem ofCoords_coordinates {R : Type} (d : Decomposition R Vertex (Fin r)) :
    ofCoords d.coordinates = d := by
  cases d; rfl

theorem constantCoeff_eqAt {q : Decomposition k Vertex (Fin r)} (hq : q.Solves)
    (abc : EquationIndex Vertex) : constantCoeff (eqAt q abc) = 0 := by
  rw [eqAt, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, eval₂_equation_gen]
  have h1 : (fun x => (constantCoeff (σ := (Variable Vertex (Fin r))) (R := k)) (C (q.coordinates x) + X x)) =
      q.coordinates := by
    funext x; simp
  simp only [Function.comp_def, h1, ofCoords_coordinates, RingHom.comp_apply, constantCoeff_C]
  rw [hq]
  exact sub_self _

end Brent.Paper2.Formal
