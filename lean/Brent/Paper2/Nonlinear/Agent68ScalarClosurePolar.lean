import Brent.Paper2.Nonlinear.Agent68ScalarClosureTangent
import Brent.Paper2.Nonlinear.Agent87LeftScalar3Donor

/-! Agent 32: eliminate the receiver-rescaling part of the raw
first derivative using the exact undeformed receiver commutation.
The remaining scalar has only donor/receiver polarized terms and the
first inverse coefficient. This is an algebraic reduction, not an
assertion that the remaining polarized expression vanishes. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent68ScalarClosurePolar
open PhysicalSource ActualNumerators ActualCrossReduction
open PhysicalReference (refJ0 refJ1)
open Agent87LeftScalar3 (bracket polar receiverPart donorPart odd_split)
open scoped BigOperators
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

theorem polar_receiver_scale (J : M8 (K:=F))
    (Rv U : Fin 2 → M8 (K:=F)) (a : F)
    (hz : bracket J (Rv 0) (Rv 1)=0) :
    polar J Rv (fun h => a • Rv h+U h)=polar J Rv U := by
  have hp :
      polar J Rv (fun h => a • Rv h+U h)=
        a • bracket J (Rv 0) (Rv 1)+
        a • bracket J (Rv 0) (Rv 1)+polar J Rv U := by
    simp only [polar,bracket,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    module
  rw [hp,hz,smul_zero,zero_add,zero_add]

theorem baseline_bracket {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) :
    bracket (refJ0 b l) (receiverPart (EtaArchive.actualSource b) 0)
      (receiverPart (EtaArchive.actualSource b) 1)=0 := by
  change R b.physical 2*inv (PhysicalReference.refR b l)*R b.physical 3-
    R b.physical 3*inv (PhysicalReference.refR b l)*R b.physical 2=0
  rw [SourceReceiverBaseline.constant_odd b o.graph.physical o.donor
    hR hO l o.refL 2 3,sub_self]

theorem raw_c_polar {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let Rv := receiverPart s
    let U := donorPart s v (mixLeft s l m)
    (Agent29FinalRemainder.unreduced b v l m 0 i j).c=
      (bracket (refJ1 b l) (Rv 0) (Rv 1)+
        polar (refJ0 b l) Rv U) i j := by
  dsimp only
  let s := EtaArchive.actualSource b
  let Rv := receiverPart s
  let U := donorPart s v (mixLeft s l m)
  have hraw : (Agent29FinalRemainder.unreduced b v l m 0 i j).c=
      (bracket (refJ1 b l) (Rv 0) (Rv 1)+
        polar (refJ0 b l) Rv (oddCoefficient s v (mixLeft s l m))) i j := by
    simp [Agent29FinalRemainder.unreduced,Agent29FinalRemainder.inverseSlots,
      commCoeff,tripleCoeff,ActualCubic.difference,oddAffine,inverseAffine,
      bracket,polar,Rv,receiverPart,s,Matrix.add_apply,Matrix.sub_apply] <;> ring
  have hs : oddCoefficient s v (mixLeft s l m)=
      fun h => mixLeft s l m 0 • Rv h+U h :=
    funext (fun h => odd_split s v (mixLeft s l m) h)
  rw [hraw,hs,polar_receiver_scale _ _ _ _ (baseline_bracket o hR hO)]

theorem raw_d_polar {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let Rv := receiverPart s
    let V := donorPart s v (mixRight s l m)
    (Agent29FinalRemainder.unreduced b v l m 0 i j).d=
      polar (refJ0 b l) Rv V i j := by
  dsimp only
  let s := EtaArchive.actualSource b
  let Rv := receiverPart s
  let V := donorPart s v (mixRight s l m)
  have hraw : (Agent29FinalRemainder.unreduced b v l m 0 i j).d=
      polar (refJ0 b l) Rv (oddCoefficient s v (mixRight s l m)) i j := by
    simp [Agent29FinalRemainder.unreduced,Agent29FinalRemainder.inverseSlots,
      commCoeff,tripleCoeff,ActualCubic.difference,oddAffine,inverseAffine,
      bracket,polar,Rv,receiverPart,s,Matrix.add_apply,Matrix.sub_apply] <;> ring
  have hs : oddCoefficient s v (mixRight s l m)=
      fun h => mixRight s l m 0 • Rv h+V h :=
    funext (fun h => odd_split s v (mixRight s l m) h)
  rw [hraw,hs,polar_receiver_scale _ _ _ _ (baseline_bracket o hR hO)]

theorem polar_linear (J : M8 (K:=F))
    (Rv U V : Fin 2 → M8 (K:=F)) (a b : F) :
    polar J Rv (fun h => a • U h-b • V h)=
      a • polar J Rv U-b • polar J Rv V := by
  simp only [polar,bracket,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add]
  module

/-- Exact tangent obstruction in terms of the actual donor and
receiver slices. No cubic pivot and no scalar receiver mixing
coefficient remains. -/
theorem tangent_polar {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (i j : Fin 8) :
    let s := EtaArchive.actualSource b
    let Rv := receiverPart s
    let U := donorPart s v (mixLeft s l m)
    let V := donorPart s v (mixRight s l m)
    let q := ActualCubic.chartCoeff b l m
    let n := Agent29FinalRemainder.unreduced b v l m 0 i j
    n.c*q.d-n.d*q.c=
      (q.d • bracket (refJ1 b l) (Rv 0) (Rv 1)+
        polar (refJ0 b l) Rv (fun h => q.d • U h-q.c • V h)) i j := by
  dsimp only
  rw [raw_c_polar o hR hO i j,raw_d_polar o hR hO i j,polar_linear]
  simp [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

end Brent.Paper2.Nonlinear.Receiving.Agent68ScalarClosurePolar
