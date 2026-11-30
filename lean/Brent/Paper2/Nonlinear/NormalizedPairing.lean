import Brent.Paper2.Nonlinear.Pairing

/-! The full-field alternating pairing implies the normalized
donor/receiver conjugacy. The two odd slices are included: no
unproved assumption that they preserve the even block is used. -/
namespace Brent.Paper2.Nonlinear.NormalizedPairing
variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
abbrev M := Matrix n n K

theorem normalized (D D1 R R1 O Di Ri Oi : M)
    (hD : D1*Di=1) (hR : R1*Ri=1) (hO : Oi*O=1)
    (h : D.transpose*O*R1=D1.transpose*O*R) :
    R*Ri=Oi*(D*Di).transpose*O := by
  have ht : Di.transpose*D1.transpose=1 := by
    rw [← Matrix.transpose_mul,hD,Matrix.transpose_one]
  have he := congrArg (fun X : M => Oi*Di.transpose*X*Ri) h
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
  rw [hl,hr] at he
  exact he.symm

theorem conjugate_commute (A B O Oi : M) (ho : O*Oi=1)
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

theorem all_normalized {K : Type*} [Field K] [CharZero K]
    (b : PhysicalSource.Base K) (u : PhysicalSource.UnitOpen b)
    (Di Ri Oi : Matrix (Fin 8) (Fin 8) K)
    (hD : PhysicalSource.D b 1*Di=1)
    (hR : PhysicalSource.R b 1*Ri=1)
    (hO : Oi*PhysicalSource.Om b=1)
    (h : Fin 4) :
    PhysicalSource.R b h*Ri=
      Oi*(PhysicalSource.D b h*Di).transpose*PhysicalSource.Om b :=
  normalized _ _ _ _ _ _ _ _ hD hR hO (PhysicalSource.full_pairing b u h)

end Brent.Paper2.Nonlinear.NormalizedPairing
