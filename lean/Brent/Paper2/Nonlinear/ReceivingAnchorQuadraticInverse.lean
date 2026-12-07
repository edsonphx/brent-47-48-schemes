import Brent.Paper2.Nonlinear.ReceivingAnchorCertificates

set_option Elab.async false

/-! A sparse rational inverse certificate for the original quadratic
receiving anchor. The existing anchor table is already bound to the
original physical source. Matrix multiplication checks the certificate
without expanding a determinant or recomputing the donor inverse.
These identities establish invertibility only. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource

/-- The two original parity blocks have a sparse rational inverse. -/
def anchorQInverse : M8 (K := Rat) :=
  !![
    -517477225/26784568512,
      3316475/418508883,
      -109375/13583057536,
      -35604205/91685638368,
      0,
      0,
      0,
      0;
    -18875/8359728,
      -2349625/200633472,
      -21875/92600064,
      -7525/82311168,
      0,
      0,
      0,
      0;
    -450/13397,
      35360/120573,
      5872375/1030175712,
      5945/19077328,
      0,
      0,
      0,
      0;
    9206000/20376837,
      -215000/6792279,
      23215625/3348071064,
      109105475/8928189504,
      0,
      0,
      0,
      0;
    0,
      0,
      0,
      0,
      -232078825/26784568512,
      1572950/418508883,
      153125/13583057536,
      35604205/183371276736;
    0,
      0,
      0,
      0,
      -34175/12539592,
      -714425/200633472,
      21875/185200128,
      10535/82311168;
    0,
      0,
      0,
      0,
      -630/13397,
      17680/120573,
      -1236125/1030175712,
      -65015/343391904;
    0,
      0,
      0,
      0,
      4603000/20376837,
      -301000/6792279,
      1496875/515087856,
      2813275/8928189504]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Exact multiplication against the original physical quadratic. -/
theorem anchor_q_inverse_left : anchorQInverse * Q anchorBase = 1 := by
  rw [anchor_q_matrix]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

/-- Square-matrix direct finiteness supplies the reverse identity. -/
theorem anchor_q_inverse_right : Q anchorBase * anchorQInverse = 1 :=
  Matrix.mul_eq_one_comm.mp anchor_q_inverse_left

/-- The certificate agrees with the original nonsingular inverse. -/
theorem anchor_q_inverse : inv (Q anchorBase) = anchorQInverse :=
  inv_of_left _ _ anchor_q_inverse_left

/-- Invertibility follows from the exact inverse certificate, without
an eight-dimensional determinant reduction. -/
theorem anchor_q_nonzero : (Q anchorBase).det ≠ 0 := by
  have h := congrArg Matrix.det anchor_q_inverse_left
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, mul_zero] at h
  exact zero_ne_one h

end Brent.Paper2.Nonlinear.Receiving
