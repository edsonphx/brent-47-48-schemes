import Brent.Paper2.Nonlinear.Agent102TangentClosureFirstOrder
import Brent.Paper2.Nonlinear.Agent68ScalarClosurePolar
import Brent.Paper2.Nonlinear.Agent52PhysicalUnits
import Brent.Paper2.Nonlinear.Agent61BoundaryClosureIntegration

/-! Agent 96: exact C195-I cancellation in the actual first-order
odd tangent. Eliminate eta, S and the root-separation denominator.
The remaining frozen-source scalar is not claimed to vanish. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent132TangentIdentity
open PhysicalSource CubicBalance ActualNumerators ActualCrossReduction
open ActualDonorCancellation ActualOddRulingDegree ActualCubic ActualAffineInverse
open Agent87LeftScalar3 Agent102TangentClosure
open PhysicalReference (refJ0 refJ1 refB rulingRatio)
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def donorNumerator (b : GraphBase F) (x : F) (h : Fin 2) : M8 :=
  X b*(x • Ba b h-Bc b h)+(x+cg b.physical) • Bc b h-b.A • Ba b h

def resolved (b : GraphBase F) (x y : F) (h : Fin 2) : M8 :=
  inv (shift (X b) x)*donorNumerator b y h

theorem Q_shift_commutes (b : GraphBase F) (x : F) :
    Commute (Q b) (shift (X b) x) := by
  show Q b*shift (X b) x=shift (X b) x*Q b
  simp only [shift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Q_X_commute b]

theorem resolved_binding (b : GraphBase F)
    (u : GraphReflection.GraphOpen b) (x y : F) (h : Fin 2)
    (hd : (D b.physical 1).det≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hx : (shift (X b) x).det≠0) :
    Q b*inv (shift (X b) x)*V b y h=resolved b x y h := by
  have hc := DonorCompatibility.commute_inverse (Q b)
    (shift (X b) x) hx (Q_shift_commutes b x)
  rw [hc.eq,mul_assoc,Q_V b u hd href hr he] <;> rfl

/-- The left odd donor slot has no eta after actual division. -/
theorem left_scaled {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    (m-l) • donorPart (EtaArchive.actualSource b) v
      (mixLeft (EtaArchive.actualSource b) l m) h=resolved b l m h := by
  let s := EtaArchive.actualSource b
  have hd := donorRefUnit b o.graph.physical o.donor
  have hs := S_factor s v l m o.sum o.prod
  unfold donorPart
  rw [← tf_fullMix]
  rw [left_cancellation b o.graph v l m h hd href o.r he hs o.shiftL o.shiftR,
    smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr o.distinct.symm),one_smul]
  exact resolved_binding b o.graph l m h hd href o.r he o.shiftL

/-- The companion slot follows by the actual ordered-root swap. -/
theorem right_scaled {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (h : Fin 2) :
    (m-l) • donorPart (EtaArchive.actualSource b) v
      (mixRight (EtaArchive.actualSource b) l m) h= -resolved b m l h := by
  have hs := left_scaled o.swapped href he h
  rw [mix_swap (EtaArchive.actualSource b) l m o.distinct] at hs
  rw [show m-l= -(l-m) by ring,neg_smul,hs]

theorem polar_right_smul (a : F) (J : M8 (K:=F))
    (A B : Fin 2 → M8 (K:=F)) :
    polar J A (fun h => a • B h)=a • polar J A B := by
  simp only [polar,bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_add]

/-- Both original raw slopes, without eta or the moving inverse S. -/
theorem linear_slots_without_eta {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (i j : Fin 8) :
    let n := Agent29FinalRemainder.unreduced b v l m 0 i j
    let A := receiverPart (EtaArchive.actualSource b)
    (m-l)*n.c=((m-l) • bracket (refJ1 b l) (A 0) (A 1)+
      polar (refJ0 b l) A (resolved b l m)) i j ∧
    (m-l)*n.d= -(polar (refJ0 b l) A (resolved b m l)) i j := by
  dsimp only
  let s := EtaArchive.actualSource b
  let A := receiverPart s
  let U := donorPart s v (mixLeft s l m)
  let W := donorPart s v (mixRight s l m)
  let J := refJ0 b l
  have hp := physical_linear_donor o hR hO i j
  change _ = (bracket (refJ1 b l) (A 0) (A 1)+polar J A U) i j ∧
    _ = (polar J A W) i j at hp
  have hU : (fun h => (m-l) • U h)=resolved b l m :=
    funext (left_scaled o href he)
  have hW : (fun h => (m-l) • W h)=fun h => -resolved b m l h :=
    funext (right_scaled o href he)
  have hu : (m-l) • polar J A U=polar J A (resolved b l m) := by
    rw [← polar_right_smul,hU]
  have hw : (m-l) • polar J A W= -polar J A (resolved b m l) := by
    rw [← polar_right_smul,hW]
    have hneg : (fun h => -resolved b m l h)=
        fun h => (-1 : F) • resolved b m l h := by
      funext h
      rw [neg_one_smul]
    rw [hneg,polar_right_smul,neg_one_smul]
  constructor
  · rw [hp.1,← hu]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add]
  · rw [hp.2,← Matrix.neg_apply,← hw] <;> rfl

/-- The scalar to evaluate directly on the actual frozen source.
Neither the eta polynomial nor a determinant-cubic slope occurs. -/
def certificate (b : GraphBase F) (l m : F) (i j : Fin 8) : F :=
  let A := receiverPart (EtaArchive.actualSource b)
  let a := pg b l*rulingD (rulingRatio b) m
  let d := pg b m*rulingD (rulingRatio b) l
  a*((m-l) • bracket (refJ1 b l) (A 0) (A 1)+
    polar (refJ0 b l) A (resolved b l m)) i j-
  d*(polar (refJ0 b l) A (resolved b m l)) i j

theorem certificate_binding {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (i j : Fin 8) :
    let n := Agent29FinalRemainder.unreduced b v l m 0 i j
    certificate b l m i j=(m-l)*
      ((pg b l*rulingD (rulingRatio b) m)*n.c+
       (pg b m*rulingD (rulingRatio b) l)*n.d) := by
  dsimp only
  have h := linear_slots_without_eta o hR hO href he i j
  dsimp only at h
  unfold certificate
  rw [← h.1]
  linear_combination -(pg b m*rulingD (rulingRatio b) l)*h.2

theorem certificate_zero_iff {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (chartCoeff b l m).ccd≠0) (i j : Fin 8) :
    let n := Agent29FinalRemainder.unreduced b v l m 0 i j
    let q := chartCoeff b l m
    certificate b l m i j=0 ↔ n.c*q.d-n.d*q.c=0 := by
  dsimp only
  let n := Agent29FinalRemainder.unreduced b v l m 0 i j
  let q := chartCoeff b l m
  let a := pg b l*rulingD (rulingRatio b) m
  let d := pg b m*rulingD (rulingRatio b) l
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have ht : q.c*a+q.d*d=0 :=
    physical_cubic_tangent o hR hO hd hc hq
  have hb := (Agent37CubicIdentity.actual_cubic_identity_both o hR hO).2
  have hqd : q.d≠0 := by
    intro hz
    apply hq
    change q.ccd=0
    rw [show q.ccd=refB b l*q.d from hb,hz,mul_zero]
  have hm := actual_ruling_roots b v l m o.p0 o.sum o.prod
  dsimp only at hm
  have ha : a≠0 := mul_ne_zero (pfG_ne b l o.refL o.gramL 0)
    (rulingD_ne b (rulingRatio b) m l hm.2.1 o.mobius)
  have hs : (m-l)≠0 := sub_ne_zero.mpr o.distinct.symm
  have hid : q.d*(a*n.c+d*n.d)=a*(n.c*q.d-n.d*q.c) := by
    linear_combination n.d*ht
  rw [certificate_binding o hR hO href he i j]
  change (m-l)*(a*n.c+d*n.d)=0 ↔ n.c*q.d-n.d*q.c=0
  constructor
  · intro hz
    have hz' := (mul_eq_zero.mp hz).resolve_left hs
    rw [hz',mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left ha
  · intro hz
    rw [hz,mul_zero] at hid
    rw [(mul_eq_zero.mp hid).resolve_left hqd,mul_zero]

end
end Brent.Paper2.Nonlinear.Receiving.Agent132TangentIdentity

namespace Brent.Paper2.Nonlinear.Agent132TangentIdentity
open Receiving PhysicalSource
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent55OddRankAlternative (rawZero cubic)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

theorem marked_certificate_iff :
    Receiving.Agent132TangentIdentity.certificate base firstRoot secondRoot 0 0=0 ↔
      rawZero.c*cubic.d-rawZero.d*cubic.c=0 :=
  Receiving.Agent132TangentIdentity.certificate_zero_iff
    (Agent34PhysicalUnits.actual_openChart 0 0)
    (Agent34PhysicalUnits.receiver_reference 0)
    (Agent34PhysicalUnits.omega_nonzero 0)
    Agent52PhysicalUnits.genericLrow_nonzero
    Agent52PhysicalUnits.generic_eta_den_nonzero
    Agent34PhysicalUnits.actual_ccd_nonzero 0 0

/-- The boundary condition comes from the existing exact CrossZeros
transport; no quadratic ruling condition remains on this route. -/
theorem marked_odd_of_certificate
    (hx : Agent33MarkedDescentChart.CrossZeros)
    (h3 : Agent44OddClosure.CubicRulingClosure)
    (hc : Receiving.Agent132TangentIdentity.certificate base firstRoot secondRoot 0 0=0) :
    Agent33MarkedDescentChart.OddZeros :=
  Agent68ScalarClosure.marked_odd_of_tangent hx
    (Agent61BoundaryClosure.boundaryClosure_of_cross hx) h3
    (sub_eq_zero.mp (marked_certificate_iff.mp hc))

end
end Brent.Paper2.Nonlinear.Agent132TangentIdentity
