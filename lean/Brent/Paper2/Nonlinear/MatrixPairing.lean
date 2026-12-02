import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing

/-! Matrix identities transporting a commuting donor family through an
exact bilinear pairing. These identities are independent of the
physical coefficient archive and use no invertibility of a varying
reference. -/
namespace Brent.Paper2.Nonlinear.NormalizedPairing
variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
abbrev M := Matrix n n K

theorem normalized (D D1 R R1 O Di Ri Oi : M (K := K) (n := n))
    (hD : D1*Di=1) (hR : R1*Ri=1) (hO : Oi*O=1)
    (h : D.transpose*O*R1=D1.transpose*O*R) :
    R*Ri=Oi*(D*Di).transpose*O := by
  have ht : Di.transpose*D1.transpose=1 := by
    rw [← Matrix.transpose_mul,hD,Matrix.transpose_one]
  have he := congrArg (fun X : M (K := K) (n := n) => Oi*Di.transpose*X*Ri) h
  have hl : Oi*Di.transpose*(D.transpose*O*R1)*Ri=
      Oi*(D*Di).transpose*O := by
    rw [Matrix.transpose_mul]
    calc
      _ = Oi*Di.transpose*D.transpose*O*(R1*Ri) := by noncomm_ring
      _ = _ := by rw [hR,mul_one]; noncomm_ring
  have hr : Oi*Di.transpose*(D1.transpose*O*R)*Ri=R*Ri := by
    calc
      _ = Oi*(Di.transpose*D1.transpose)*O*R*Ri := by noncomm_ring
      _ = _ := by rw [ht,mul_one,hO,one_mul]
  dsimp only at he
  rw [hl,hr] at he
  exact he.symm

theorem conjugate_commute (A B O Oi : M (K := K) (n := n)) (ho : O*Oi=1)
    (h : Commute A B) :
    Commute (Oi*A.transpose*O) (Oi*B.transpose*O) := by
  show (Oi*A.transpose*O)*(Oi*B.transpose*O)=
    (Oi*B.transpose*O)*(Oi*A.transpose*O)
  have ht : A.transpose*B.transpose=B.transpose*A.transpose := by
    rw [← Matrix.transpose_mul,← Matrix.transpose_mul,h.eq]
  calc
    _ = Oi*A.transpose*(O*Oi)*B.transpose*O := by noncomm_ring
    _ = Oi*(A.transpose*B.transpose)*O := by rw [ho]; noncomm_ring
    _ = Oi*(B.transpose*A.transpose)*O := by rw [ht]
    _ = _ := by
      calc
        _ = Oi*B.transpose*(O*Oi)*A.transpose*O := by rw [ho]; noncomm_ring
        _ = _ := by noncomm_ring

end Brent.Paper2.Nonlinear.NormalizedPairing
