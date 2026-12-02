import Brent.Paper2.Nonlinear.ReducedEvenPencil

/-! Explicit polynomial quotients for the adjugate coefficients of the
original unshifted source pencil. No source factor is inverted. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFactorization
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

def quotient (b : Base K) (i : Fin 4) : M4 (K := K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  ![!![-8*A^4*T*r*(s-1)*(A+T*s)*(A-T)*(T+1),
      8*A^4*T*r*(r+1)*(A+T*s)*(A-T)*(T+1),
      0,
      0;
      -8*A^4*T*s*(s-1)*(T*r+1)*(A-T)*(T+1),
      8*A^4*T*s*(r+1)*(T*r+1)*(A-T)*(T+1),
      0,
      0;
      -16*A^4*T*s*r*(A+1)*(A+T^2)*(s-1)*(A-T)*(T+1),
      16*A^4*T*s*r*(A+1)*(A+T^2)*(r+1)*(A-T)*(T+1),
      0,
      0;
      0,
      0,
      0,
      0],
    !![8*A^3*T*(A*T^2*s*r^2 - A^2*T*s*r^2 + A*T*s*r^2 - A^2*s*r^2 - A*T^3*s^2*r + T^3*s^2*r - 4*A*T^2*s^2*r + A^2*T*s^2*r - A*T*s^2*r + 2*A*T^3*s*r - T^3*s*r - 2*A^2*T^2*s*r + 7*A*T^2*s*r - 7*A^2*T*s*r + 2*A*T*s*r + A^3*s*r - 2*A^2*s*r + A^2*T^2*r - A*T^2*r + 4*A^2*T*r - A^3*r + A^2*r + A*T^3*s - A^2*T^2*s + A*T^2*s - A^2*T*s),
      8*A^3*T*r*(A*T^3*s*r - T^3*s*r + 5*A*T^2*s*r - 2*A^2*T*s*r + 2*A*T*s*r - A^2*s*r + A^2*T^2*r - 2*A*T^2*r + 5*A^2*T*r - A*T*r - A^3*r + 2*A^2*r + 2*A*T^3*s - T^3*s - A^2*T^2*s + 5*A*T^2*s - 2*A^2*T*s + A*T*s - A*T^3 + 2*A^2*T^2 - 2*A*T^2 + 5*A^2*T - A^3 + A^2),
      -4*A^3*T*r*(s-1)*(A-T),
      -4*A^3*T*r*(r+1)*(A-T);
      -8*A^3*T*s*(A*T^3*s*r - T^3*s*r + 5*A*T^2*s*r - 2*A^2*T*s*r + 2*A*T*s*r - A^2*s*r - A*T^3*r + 2*T^3*r - 5*A*T^2*r + T^2*r + A^2*T*r - 2*A*T*r + 2*A*T^2*s - T^2*s - A^2*T*s + 5*A*T*s - 2*A^2*s + A*s + T^3 - 2*A*T^2 + 2*T^2 - 5*A*T + A^2 - A),
      8*A^3*T*(A*T^3*s*r^2 - T^3*s*r^2 + 4*A*T^2*s*r^2 - A^2*T*s*r^2 + A*T*s*r^2 - A*T^2*s^2*r + A^2*T*s^2*r - A*T*s^2*r + A^2*s^2*r + A*T^3*s*r - 2*T^3*s*r + 7*A*T^2*s*r - 2*T^2*s*r - 2*A^2*T*s*r + 7*A*T*s*r - 2*A^2*s*r + A*s*r + T^3*r - A*T^2*r + T^2*r - A*T*r + A*T^2*s - T^2*s + 4*A*T*s - A^2*s + A*s),
      4*A^3*T*s*(r+1)*(T+1),
      -4*A^3*T*r*(s-1)*(T+1);
      -16*A^3*T*s*r*(A+1)*(A+T^2)*(s-1)*(A*T^2 - T^2 + 4*A*T - A^2 + A),
      16*A^3*T*s*r*(A+1)*(A+T^2)*(r+1)*(A*T^2 - T^2 + 4*A*T - A^2 + A),
      8*A^3*T*(A*T*s*r^2 + A*s*r^2 + A*T*s^2*r - A^2*s^2*r + A*T^2*s*r + T^2*s*r + A^2*s*r + A*s*r - T^2*r + A*T*r + A*T^2*s + A*T*s),
      -8*A^3*T*r*(A^2*s*r + A*s*r - T^2*r - A*r + A*T^2*s + A^2*s - A*T^2 - T^2);
      -16*A^3*T*s^2*(A+1)*(A+T^2)*(r+1)*(A-T)*(T+1),
      -16*A^3*T*s*r*(A+1)*(A+T^2)*(s-1)*(A-T)*(T+1),
      -8*A^3*T*s*(A*T*s*r + T*s*r + T^2*r + A*r + T^2*s + A*s + A*T + T),
      8*A^3*T*(T^2*s*r^2 - A*T*s*r^2 + T^2*s^2*r + T*s^2*r - A*T*r - A*r + T*s - A*s)],
    !![-8*A^3*T*(A*T^2*s*r^2 - T^2*s*r^2 + 4*A*T*s*r^2 - A^2*s*r^2 + A*s*r^2 + T^3*s^2*r - A*T^2*s^2*r + T^2*s^2*r - A*T*s^2*r + A*T^3*s*r - 2*T^3*s*r + 7*A*T^2*s*r - 2*T^2*s*r - 2*A^2*T*s*r + 7*A*T*s*r - 2*A^2*s*r + A*s*r - A*T^2*r + A^2*T*r - A*T*r + A^2*r + A*T^3*s - T^3*s + 4*A*T^2*s - A^2*T*s + A*T*s),
      8*A^3*T*r*(T^3*s*r - 2*A*T^2*s*r + 2*T^2*s*r - 5*A*T*s*r + A^2*s*r - A*s*r + 2*A*T^2*r - T^2*r - A^2*T*r + 5*A*T*r - 2*A^2*r + A*r - A*T^3*s + 2*T^3*s - 5*A*T^2*s + T^2*s + A^2*T*s - 2*A*T*s + A*T^3 - T^3 + 5*A*T^2 - 2*A^2*T + 2*A*T - A^2),
      -4*A^3*T*r*(s-1)*(T+1),
      -4*A^3*T*r*(r+1)*(T+1);
      -8*A^2*T*s*(A*T^3*s*r - 2*A^2*T^2*s*r + 2*A*T^2*s*r - 5*A^2*T*s*r + A^3*s*r - A^2*s*r - 2*A*T^3*r + T^3*r + A^2*T^2*r - 5*A*T^2*r + 2*A^2*T*r - A*T*r - A^2*T^2*s + 2*A*T^2*s - 5*A^2*T*s + A*T*s + A^3*s - 2*A^2*s - A*T^3 + T^3 - 5*A*T^2 + 2*A^2*T - 2*A*T + A^2),
      8*A^2*T*(A*T^3*s*r^2 - A^2*T^2*s*r^2 + A*T^2*s*r^2 - A^2*T*s*r^2 + A^2*T^2*s^2*r - A*T^2*s^2*r + 4*A^2*T*s^2*r - A^3*s^2*r + A^2*s^2*r + 2*A*T^3*s*r - T^3*s*r - 2*A^2*T^2*s*r + 7*A*T^2*s*r - 7*A^2*T*s*r + 2*A*T*s*r + A^3*s*r - 2*A^2*s*r - A*T^3*r + T^3*r - 4*A*T^2*r + A^2*T*r - A*T*r + A*T^2*s - A^2*T*s + A*T*s - A^2*s),
      -4*A^2*T*s*(r+1)*(A-T),
      4*A^2*T*r*(s-1)*(A-T);
      16*A^3*T*s*r*(A+1)*(A+T^2)*(s-1)*(A-T)*(T+1),
      -16*A^3*T*s*r*(A+1)*(A+T^2)*(r+1)*(A-T)*(T+1),
      8*A^3*T*(T*s*r^2 - A*s*r^2 - A*T*s^2*r - A*s^2*r + T^2*r + T*r + T^2*s - A*T*s),
      -8*A^3*T*r*(A*T*s*r + T*s*r + T^2*r + A*r + T^2*s + A*s + A*T + T);
      -16*A^2*T*s^2*(A+1)*(A+T^2)*(r+1)*(A*T^2 - T^2 + 4*A*T - A^2 + A),
      -16*A^2*T*s*r*(A+1)*(A+T^2)*(s-1)*(A*T^2 - T^2 + 4*A*T - A^2 + A),
      -8*A^2*T*s*(A*T^2*s*r + T^2*s*r - A*T^2*r - A^2*r + T^2*s + A*s - A^2 - A),
      -8*A^2*T*(A*T^2*s*r^2 + A*T*s*r^2 - T^2*s^2*r + A*T*s^2*r + A*T^2*s*r + T^2*s*r + A^2*s*r + A*s*r + A*T*r - A^2*r + A*T*s + A*s)],
    !![8*A^3*T*s*(r+1)*(T+r)*(A-T)*(T+1),
      8*A^3*T*r*(s-1)*(T+r)*(A-T)*(T+1),
      0,
      0;
      -8*A^2*T*s*(r+1)*(A*s+T)*(A-T)*(T+1),
      -8*A^2*T*r*(s-1)*(A*s+T)*(A-T)*(T+1),
      0,
      0;
      0,
      0,
      0,
      0;
      16*A^2*T*s^2*(A+1)*(A+T^2)*(r+1)*(A-T)*(T+1),
      16*A^2*T*s*r*(A+1)*(A+T^2)*(s-1)*(A-T)*(T+1),
      0,
      0]] i

end Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFactorization
