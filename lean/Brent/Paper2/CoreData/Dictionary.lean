import Brent.Paper2.Core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact polynomial dictionary for the original raw five-base section.
Source: DPS48_ambient_marked_reduction.zip / inputs/ambient-source.zip /
cycle_001_ambient_germ_equivalence/cycle120/section.json.
Original member SHA-256:
a22763a78bae7881d0207c7e74cf10b0e85656c16b3d3e3944255ec2cfcfbd4c
The sixth raw variable is set to one. Equal monomials are combined;
there are 59 distinct numerator/denominator polynomials, 92 monomials.
The dictionary is data, not a certificate of the off-shell embedding. -/
namespace Brent.Paper2.ActualCore
open MvPolynomial

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

abbrev P := MvPolynomial (Fin 5) Rat

noncomputable def poly : Fin 59 → P :=
  ![0,
    C (1 : Rat),
    C (2 : Rat),
    C (-2 : Rat) * (X (3 : Fin 5)),
    C (1/2 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1/2 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)),
    C (1 : Rat) * (X (2 : Fin 5)) * (X (4 : Fin 5)),
    C (-1 : Rat) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (-1 : Rat) * (X (1 : Fin 5)),
    C (1/2 : Rat) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1/2 : Rat) * (X (1 : Fin 5)),
    C (-1/2 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (-1/2 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)),
    C (-2 : Rat),
    C (-2 : Rat) + C (1 : Rat) * (X (1 : Fin 5)),
    C (2 : Rat) * (X (1 : Fin 5)),
    C (1 : Rat) * (X (1 : Fin 5)),
    C (-4 : Rat) * (X (2 : Fin 5)) + C (2 : Rat) * (X (1 : Fin 5)),
    C (1 : Rat) * (X (2 : Fin 5)),
    C (-2 : Rat) * (X (2 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)),
    C (-2 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5))^2,
    C (-1 : Rat),
    C (1 : Rat) * (X (1 : Fin 5)) * (X (3 : Fin 5)),
    C (-2 : Rat) * (X (2 : Fin 5)) * (X (4 : Fin 5)),
    C (1 : Rat) * (X (2 : Fin 5)) * (X (3 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5)) * (X (3 : Fin 5)),
    C (1 : Rat) * (X (3 : Fin 5)),
    C (2 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)),
    C (1 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)),
    C (-2 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (-2 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5))^2,
    C (2 : Rat) * (X (2 : Fin 5)) * (X (4 : Fin 5)),
    C (1 : Rat) * (X (0 : Fin 5)),
    C (2 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (3 : Fin 5)) * (X (4 : Fin 5)) + C (-2 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) * (X (3 : Fin 5)) * (X (4 : Fin 5)) + C (-2 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)) * (X (3 : Fin 5)),
    C (1 : Rat) * (X (0 : Fin 5))^2 * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5))^2 * (X (1 : Fin 5)),
    C (-1 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (3 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) * (X (3 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)) * (X (3 : Fin 5)),
    C (1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)),
    C (-1 : Rat) * (X (0 : Fin 5)),
    C (-2 : Rat) * (X (3 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5)) * (X (3 : Fin 5)),
    C (-2 : Rat) * (X (2 : Fin 5))^2,
    C (-2 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (3 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5))^2 * (X (3 : Fin 5)),
    C (2 : Rat) * (X (2 : Fin 5))^2 * (X (4 : Fin 5)),
    C (1 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (3 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5))^2 * (X (3 : Fin 5)),
    C (-1 : Rat) * (X (2 : Fin 5)),
    C (2 : Rat) * (X (1 : Fin 5)) + C (-1 : Rat) * (X (1 : Fin 5))^2,
    C (-2 : Rat) * (X (1 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5))^2,
    C (1 : Rat) * (X (1 : Fin 5))^2,
    C (-2 : Rat) * (X (2 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5)),
    C (-4 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)),
    C (1 : Rat) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (1 : Fin 5)),
    C (-2 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)) * (X (2 : Fin 5)),
    C (4 : Rat) * (X (2 : Fin 5)) * (X (4 : Fin 5)),
    C (-1/2 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (-1/2 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5))^2,
    C (-1 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)),
    C (-1 : Rat) * (X (0 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (-1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)),
    C (2 : Rat) * (X (2 : Fin 5)),
    C (-4 : Rat) * (X (2 : Fin 5)) * (X (4 : Fin 5)),
    C (1/2 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (1/2 : Rat) * (X (1 : Fin 5))^2,
    C (-1/2 : Rat) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (-1/2 : Rat) * (X (1 : Fin 5))^2,
    C (1 : Rat) * (X (2 : Fin 5))^2 * (X (4 : Fin 5)),
    C (-1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5)) * (X (2 : Fin 5)) * (X (4 : Fin 5)) + C (-1 : Rat) * (X (0 : Fin 5)) * (X (1 : Fin 5))^2,
    C (4 : Rat) * (X (1 : Fin 5)),
    C (2 : Rat) * (X (1 : Fin 5))^2 * (X (4 : Fin 5)),
    C (2 : Rat) * (X (1 : Fin 5)) * (X (4 : Fin 5)),
    C (2 : Rat) + C (-1 : Rat) * (X (1 : Fin 5))]

def valueAtMark : Fin 59 → Rat :=
  ![0, 1, 2, -2, 1, 1, -2, 1, -1, -2, -1, 2, 1, -2, 1, -1, -1, -1, 1, -2, 2, 1, 2, 2, -2, 2, 1, -2, 2, 1, 1, -1, -1, -2, -1, 2, 2, -1, 1, -1, 1, -1, -4, 2, -1, 4, -1, 1, -2, 2, -4, 1, -1, 1, -2, 4, 2, 2, 1]

theorem eval_poly (i : Fin 59) :
    MvPolynomial.eval (fun _ : Fin 5 => (1 : Rat)) (poly i) =
      valueAtMark i := by
  fin_cases i <;> norm_num [poly,valueAtMark]

end Brent.Paper2.ActualCore
