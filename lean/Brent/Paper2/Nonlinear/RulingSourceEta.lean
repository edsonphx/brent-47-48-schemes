import Brent.Paper2.Nonlinear.RulingSourceSquareData
import Brent.Paper2.Nonlinear.EtaPolynomialFactorization

/-! The donor determinant source square and the archived eta denominator
are the same original polynomial in all six physical coordinates. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem pp_eq_etaPiece (b : Base K) :
    pp b = EtaPolynomialFactorization.denominatorPiece18 b := by
  simp only [pp, wSquare, j5, k,
    EtaPolynomialFactorization.denominatorPiece18,
    EtaPolynomialFactorization.commonQuadratic,
    EtaPolynomialFactorization.j5]
  ring

theorem qq_eq_etaPiece (b : Base K) :
    qq b = EtaPolynomialFactorization.denominatorPiece10 b := by
  simp only [qq, wSquare, j6, k,
    EtaPolynomialFactorization.denominatorPiece10,
    EtaPolynomialFactorization.commonQuadratic,
    EtaPolynomialFactorization.j6]
  ring

theorem pqPlus_eq_etaPiece (b : Base K) :
    pqPlus b = EtaPolynomialFactorization.denominatorPiece17 b := by
  simp only [pqPlus, wSquare, j5, j6, k,
    EtaPolynomialFactorization.denominatorPiece17,
    EtaPolynomialFactorization.commonQuadratic,
    EtaPolynomialFactorization.j5, EtaPolynomialFactorization.j6,
    EtaPolynomialFactorization.j12]
  ring

theorem pqMinus_eq_etaPiece (b : Base K) :
    pqMinus b = EtaPolynomialFactorization.denominatorPiece16 b := by
  simp only [pqMinus, wSquare, j5, j6, k,
    EtaPolynomialFactorization.denominatorPiece16,
    EtaPolynomialFactorization.commonQuadratic,
    EtaPolynomialFactorization.j5, EtaPolynomialFactorization.j6,
    EtaPolynomialFactorization.j13]
  ring

/-- The equality includes degenerate source and graph parameters;
neither side is cancelled or assumed to be a unit. -/
theorem sourceSquareRoot_eq_etaDen (b : Base K) :
    sourceSquareRoot b = EtaDivisionData.etaDen b := by
  rw [sourceSquareRoot, pp_eq_etaPiece, qq_eq_etaPiece,
    pqPlus_eq_etaPiece, pqMinus_eq_etaPiece,
    EtaPolynomialFactorization.etaDen_factorization]
  simp only [j5, j6, j12, j13, EtaPolynomialFactorization.j5,
    EtaPolynomialFactorization.j6, EtaPolynomialFactorization.j12,
    EtaPolynomialFactorization.j13]
  ring

end Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
