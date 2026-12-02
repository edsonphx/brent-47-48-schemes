import Brent.Paper2.Nonlinear.CrossPolynomialOperator
import Brent.Paper2.Nonlinear.SpectralProjectorBinding

/-! Bind the sample-specific interior cross rows to the generic
matrix projector identities over a commutative coefficient ring. -/
namespace Brent.Paper2.Nonlinear.CrossProjectorBinding
open scoped BigOperators
open CrossPolynomialOperator

variable {R : Type*} [CommRing R]

/-- First group of sixteen rows in the archived cross operator.
The two remainders here are the actual cross numerators in the
cubic quotient (subtracting a multiple of the cubic is immaterial).
This is the exact matrix-to-Kronecker binding of the swap equation. -/
theorem swap_row (a : Data R) (g : Fin 2) (c d : R) (el em : M R 8)
    (hh : Even8 (H a.right d)) (hj : Even8 (J a.left c))
    (hs : (H a.right d*J a.left c)*em*(J a.left c*H a.right d)=
      -(q a.left c*q a.right d) • el) :
    (sample a g c d).q • vec (offBlock el g)+
      (sample a g c d).K.mulVec (vec (offBlock em g))=0 := by
  have he : blockAt8 ((H a.right d*J a.left c)*em*(J a.left c*H a.right d))
      g (other g)=blockAt8 (-(q a.left c*q a.right d) • el) g (other g) :=
    congrArg (fun M : M R 8 => offBlock M g) hs
  rw [blockAt8_right _ _ (even8_mul hj hh),
    blockAt8_left _ _ (even8_mul hh hj),blockAt8_smul] at he
  change (q a.left c*q a.right d) • vec (offBlock el g)+
    (kron (block (H a.right d*J a.left c) g)
      (block (J a.left c*H a.right d) (other g)).transpose).mulVec
        (vec (offBlock em g))=0
  rw [kron_action]
  simp only [offBlock]
  rw [he,vec_smul,neg_smul,add_neg_cancel]

/-- All 48 interior cross rows follow from the actual matrix
numerators, the affine-inverse identities and even characteristic
equality. This theorem does not use any rank witness. -/
theorem interior_constraints (a : Data R) (g : Fin 2) (c d : R)
    (n el em : M R 8)
    (hHl : Even8 (H a.left c)) (hHm : Even8 (H a.right d))
    (hJl : Even8 (J a.left c)) (hJm : Even8 (J a.right d))
    (h1 : J a.left c*H a.left c=q a.left c • (1 : M R 8))
    (h2 : H a.left c*J a.left c=q a.left c • (1 : M R 8))
    (h3 : H a.right d*J a.right d=q a.right d • (1 : M R 8))
    (h4 : J a.right d*H a.right d=q a.right d • (1 : M R 8))
    (hcl : (block (H a.right d*J a.left c) g).charpoly=
      (block (H a.right d*J a.left c) (other g)).charpoly)
    (hcm : (block (H a.left c*J a.right d) g).charpoly=
      (block (H a.left c*J a.right d) (other g)).charpoly)
    (hel : el=CommutatorIdentities.cross (H a.right d) (J a.left c) n)
    (hem : em=CommutatorIdentities.cross (H a.left c) (J a.right d) n) :
    (sample a g c d).q • vec (offBlock el g)+
        (sample a g c d).K.mulVec (vec (offBlock em g))=0 ∧
      (sample a g c d).P.mulVec (vec (offBlock el g))=0 ∧
      (sample a g c d).Q.mulVec (vec (offBlock em g))=0 := by
  constructor
  · apply swap_row a g c d el em hHm hJl
    rw [hel,hem]
    exact full_root_swap _ _ _ _ _ _ _ h1 h2 h3 h4
  · constructor
    · rw [hel]
      exact projector_cross _ _ n g hHm hJl hcl
    · rw [hem]
      exact projector_cross _ _ n g hHl hJm hcm

end Brent.Paper2.Nonlinear.CrossProjectorBinding
