import Brent.Paper2.Nonlinear.Agent102TangentClosureDirection
import Brent.Paper2.Nonlinear.Agent87LeftScalar3Donor

/-! Agent 66: exact first-order coefficient cancellation. The scalar
receiver-rescaling part contributes nothing, even before imposing the
cubic tangent. All remaining first-order terms are retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent102TangentClosure

open PhysicalSource ActualNumerators ActualCrossReduction
open Agent87LeftScalar3
open PhysicalReference (refJ0 refJ1 refR)

noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

theorem polar_receiver_rescaling (J : M8 (K:=F))
    (A B : Fin 2 → M8 (K:=F)) (a : F)
    (h : bracket J (A 0) (A 1) = 0) :
    polar J A (fun k => a • A k+B k) = polar J A B := by
  calc
    _ = (a+a) • bracket J (A 0) (A 1) + polar J A B := by
      simp only [polar,bracket,Matrix.mul_add,Matrix.add_mul,
        Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,add_smul]
      module
    _ = _ := by rw [h,smul_zero,zero_add]

theorem physical_linear_slots (b : GraphBase F) (v : Input F) (l m : F)
    (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let n := Agent29FinalRemainder.unreduced b v l m 0 i j
    let A := receiverPart s
    n.c = (bracket (refJ1 b l) (A 0) (A 1) +
      polar (refJ0 b l) A (oddCoefficient s v (mixLeft s l m))) i j ∧
    n.d = (polar (refJ0 b l) A (oddCoefficient s v (mixRight s l m))) i j := by
  dsimp only
  constructor <;>
    simp [Agent29FinalRemainder.unreduced,Agent29FinalRemainder.inverseSlots,
      commCoeff,tripleCoeff,ActualCubic.difference,oddAffine,inverseAffine,
      receiverPart,polar,bracket,Matrix.add_apply,Matrix.sub_apply] <;> ring

/-- The entire receiving-rescaling part of both raw linear
    coefficients cancels by the independently proved source identity. -/
theorem physical_linear_donor {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let n := Agent29FinalRemainder.unreduced b v l m 0 i j
    let A := receiverPart s
    n.c = (bracket (refJ1 b l) (A 0) (A 1) +
      polar (refJ0 b l) A (donorPart s v (mixLeft s l m))) i j ∧
    n.d = (polar (refJ0 b l) A (donorPart s v (mixRight s l m))) i j := by
  dsimp only
  let s := EtaArchive.actualSource b
  let A := receiverPart s
  have h0 : bracket (refJ0 b l) (A 0) (A 1)=0 := by
    apply sub_eq_zero.mpr
    simpa [A,s,receiverPart,oddIndex,PhysicalReference.refJ0] using
      SourceReceiverBaseline.constant_odd b o.graph.physical o.donor hR hO l o.refL 2 3
  have hp (p : Fin 4 → F) :
      polar (refJ0 b l) A (oddCoefficient s v p) =
      polar (refJ0 b l) A (donorPart s v p) := by
    have hs : oddCoefficient s v p =
        fun k => p 0 • A k+donorPart s v p k :=
      funext (fun k => odd_split s v p k)
    rw [hs,polar_receiver_rescaling _ _ _ _ h0]
  have h := physical_linear_slots b v l m i j
  change _ = (bracket (refJ1 b l) (A 0) (A 1) +
      polar (refJ0 b l) A (oddCoefficient s v (mixLeft s l m))) i j ∧
    _ = (polar (refJ0 b l) A (oddCoefficient s v (mixRight s l m))) i j at h
  rw [hp,hp] at h
  exact h

end
end Brent.Paper2.Nonlinear.Receiving.Agent102TangentClosure
