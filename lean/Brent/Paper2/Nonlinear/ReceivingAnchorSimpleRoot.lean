import Brent.Paper2.Nonlinear.ReceivingAnchorCertificates
import Mathlib.Algebra.Polynomial.Derivative

set_option Elab.async false

/-! A centered certificate for the original u=1 receiving cubic.
The slope is the original Q times the original zeroth donor block.
The constant matrix is already bound to the original selected
rational receiving input in ReceivingAnchorCertificates. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource

/-- The exact slope of the original receiving numerator pencil. -/
def anchorCubicSlope : M8 (K := Rat) :=
  !![
    -21310724754409590677559/108013588524250361875,
      340893344654923769854656/108013588524250361875,
      -1361911464556378953294/4696242979315233125,
      88072592441931862512/21602717704850072375,
      0,
      0,
      0,
      0;
    6337711505033169253176/108013588524250361875,
      -232965793572289628194239/108013588524250361875,
      650146495872909237888/4696242979315233125,
      1984871698861481679/8641087081940028950,
      0,
      0,
      0,
      0;
    -12827554070523088815873792/2700339713106259046875,
      383688518237263430832549888/2700339713106259046875,
      -51761331152889537699108/4696242979315233125,
      20067998349095918563968/756095119669752533125,
      0,
      0,
      0,
      0;
    577175807490541737984/57301638474403375,
      -153831312394789365762048/744921300167243875,
      571313244715292673504/32387882615967125,
      -207218135427992800056/1042889820234141425,
      0,
      0,
      0,
      0;
    0,
      0,
      0,
      0,
      1027145360322232429557/21602717704850072375,
      -128752891917188213240832/108013588524250361875,
      8456907041348905945974/108013588524250361875,
      -46786395833535428076/21602717704850072375;
    0,
      0,
      0,
      0,
      -377375315388532462416/21602717704850072375,
      24667167919271949474753/108013588524250361875,
      -6979962481449852793962/108013588524250361875,
      -23598076907192343753/43205435409700144750;
    0,
      0,
      0,
      0,
      -2493263194060407171105024/540067942621251809375,
      220874331042942261744439296/2700339713106259046875,
      -16905943308734229519929916/2700339713106259046875,
      21650420482977143655864/756095119669752533125;
    0,
      0,
      0,
      0,
      20296823915649260233728/4320543540970014475,
      -1385473370366508364118016/21602717704850072375,
      119917661944440926643408/21602717704850072375,
      -106141032867906422136/1209752191471604053]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_cubic_slope :
    Q anchorBase * D anchorBase.physical 0 = anchorCubicSlope := by
  rw [anchor_q_matrix]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

/-- Translate the receiving variable so that its original anchor is zero. -/
noncomputable def anchorCenteredCubic : Polynomial Rat :=
  let P : M8 (K := Polynomial Rat) := fun i j =>
    Polynomial.C (anchorCubicMatrix i j) +
      Polynomial.C (anchorCubicSlope i j) * Polynomial.X
  SmallDet.det4 (block P 0) - SmallDet.det4 (block P 1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_centered_derivative :
    anchorCenteredCubic.derivative.eval 0 =
      -1199808038985519629475423637979950785281588119898719037339428122680651892789483651050016574814205259410532249839470592/41632078470084250538389481179605316891872194758391030450943361994479019307551411465909067990779876708984375 := by
  simp only [anchorCenteredCubic, SmallDet.det4, SmallDet.det3, block,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.submatrix_apply,
    Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_neg, Polynomial.derivative_one,
    Polynomial.derivative_zero, Polynomial.derivative_natCast,
    Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_zero, Polynomial.eval_natCast, Polynomial.eval_intCast,
    Polynomial.eval_C, Polynomial.eval_X]
  decide +kernel

theorem anchor_centered_simple : anchorCenteredCubic.derivative.eval 0 ≠ 0 := by
  rw [anchor_centered_derivative]
  decide +kernel

end Brent.Paper2.Nonlinear.Receiving
