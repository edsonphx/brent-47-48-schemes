import Brent.Paper2.Nonlinear.CofactorCommutation
import Brent.Paper2.Nonlinear.MatrixPairing

/-! Transport of a commuting donor family through an exact bilinear
pairing, with no invertibility condition on its varying receiving member. -/
namespace Brent.Paper2.Nonlinear.NormalizedPairing
variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

/-- The full bilinear pairing transports all donor commutators and then
annihilates every receiving cofactor commutator. In particular the
middle receiving member need not be invertible. -/
theorem paired_family_cofactor_zero {κ : Type*}
    (D E : κ → Matrix n n K) (r : κ) (O Di Ri Oi : Matrix n n K)
    (hD : D r * Di = 1) (hR : E r * Ri = 1) (hO : Oi * O = 1)
    (hpair : ∀ i, (D i).transpose * O * E r = (D r).transpose * O * E i)
    (hcomm : ∀ i j, Commute (D i * Di) (D j * Di)) (i s j : κ) :
    E i * (E s).adjugate * E j - E j * (E s).adjugate * E i = 0 := by
  have hn (k : κ) : E k * Ri = Oi * (D k * Di).transpose * O :=
    normalized _ _ _ _ _ _ _ _ hD hR hO (hpair k)
  apply CofactorCommutation.family_cofactor_zero E (E r) Ri (mul_eq_one_comm.mp hR)
  intro k l
  rw [hn k, hn l]
  exact conjugate_commute _ _ _ _ (mul_eq_one_comm.mp hO) (hcomm k l)

end Brent.Paper2.Nonlinear.NormalizedPairing
