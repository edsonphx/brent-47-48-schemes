import Brent.Paper2.Ambient.FixedCoreResidual

/-! Every equation on the fixed core slice is precisely the image
of the fixed-target 512-vector. The split inverse proves the
converse over arbitrary rational coefficient rings. -/
namespace Brent.Paper2.Ambient.MarkedEmbedding
open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem left_mapped (f : Rat →+* R) :
    tensorLeft (L0.map f) (L1.map f) (L2.map f) *
      tensorMap (E0.map f) (E1.map f) (E2.map f)=1 := by
  apply tensor_left_inverse
  · simpa [← Matrix.map_mul] using congrArg (fun M : Matrix (Fin 8) (Fin 8) Rat => M.map f) left_inverse0
  · simpa [← Matrix.map_mul] using congrArg (fun M : Matrix (Fin 8) (Fin 8) Rat => M.map f) left_inverse1
  · simpa [← Matrix.map_mul] using congrArg (fun M : Matrix (Fin 8) (Fin 8) Rat => M.map f) left_inverse2

theorem lift_solves_iff (f : Rat →+* R) (x : Tuple R) :
    (liftTuple f x).Solves ↔ coreTensor x=coreTensor (markedTuple f) := by
  constructor
  · intro hs
    have hzero : (tensorMap (E0.map f) (E1.map f) (E2.map f)).mulVec
        (coreTensor x-coreTensor (markedTuple f))=0 := by
      funext e
      rw [← residual_identity f x e,hs,sub_self]
      rfl
    have h := congrArg (fun y => (tensorLeft (L0.map f) (L1.map f) (L2.map f)).mulVec y) hzero
    simp only [Matrix.mulVec_mulVec,left_mapped,Matrix.one_mulVec,Matrix.mulVec_zero] at h
    exact sub_eq_zero.mp h
  · intro hs a b c
    apply sub_eq_zero.mp
    let e : Large := (entryEquiv a,entryEquiv b,entryEquiv c)
    have h := residual_identity f x e
    rw [hs,sub_self,Matrix.mulVec_zero] at h
    simpa [e,entry_roundtrip] using h

end Brent.Paper2.Ambient.MarkedEmbedding
