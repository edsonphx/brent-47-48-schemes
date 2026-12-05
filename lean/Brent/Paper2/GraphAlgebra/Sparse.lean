import Brent.Paper2.GraphAlgebra.Basic
import Brent.Paper2.PolyCertificate

namespace Brent.Paper2.GraphAlgebra

section Sparse
variable {σ S : Type*} [DecidableEq σ] [CommRing S]

abbrev PPair (σ : Type*) := Pair (MvPolynomial σ Int)

/-- Exact sparse polynomial coefficients can be checked separately on
the even and odd parts and transported to the actual graph chart.
Neither reduction modulo a prime nor sampling graph points occurs here. -/
theorem graph_zero_of_checks (f : MvPolynomial σ Int →+* S) (y : S)
    (a b : PolyCertificate.Sparse σ)
    (ha : PolyCertificate.checkZero a = true)
    (hb : PolyCertificate.checkZero b = true) :
    eval f y (⟨PolyCertificate.denote a,PolyCertificate.denote b⟩ :
      PPair σ) = 0 := by
  simp [eval,PolyCertificate.zero_of_checkZero a ha,
    PolyCertificate.zero_of_checkZero b hb]

theorem graph_eq_of_checks (f : MvPolynomial σ Int →+* S) (y : S)
    (a b c d : PolyCertificate.Sparse σ)
    (he : PolyCertificate.checkZero (a++PolyCertificate.neg c) = true)
    (ho : PolyCertificate.checkZero (b++PolyCertificate.neg d) = true) :
    eval f y (⟨PolyCertificate.denote a,PolyCertificate.denote b⟩ : PPair σ) =
    eval f y (⟨PolyCertificate.denote c,PolyCertificate.denote d⟩ : PPair σ) := by
  exact eval_eq_of_coefficients f y _ _
    (PolyCertificate.equality_of_checked_difference a c he)
    (PolyCertificate.equality_of_checked_difference b d ho)

end Sparse

end Brent.Paper2.GraphAlgebra
